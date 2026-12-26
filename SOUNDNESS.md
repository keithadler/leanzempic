# Soundness of the ownership analysis

`Zempic/Own.lean` decides when an array operation may update in place. A wrong "yes" makes the
program compute a different answer, silently. This document states exactly what is claimed, why it
should hold, and how it was tested. The [checked transfer rules](#ownership-across-incoming-edges) and
[heap invariant](#array-histories-and-field-access) cover parts of the analysis.
The full claim below remains an argument supported by differential tests.

## The claim

If the analysis marks an operation `op a ...` as in place, then in every execution of the generated
program, at the moment `op` runs:

1. `a` is referenced by nothing else that can be read later (no other variable, no data structure,
   no closure, no other call frame), and
2. `a` itself is not read after `op`.

Under (1) and (2) updating `a`'s buffer is indistinguishable from creating a new array.

## Why it should hold

The analysis tracks, for each variable, one of `top` (nothing known), `own` (a uniquely held array)
or `con` (a uniquely held constructor cell with known field ownership). Ownership is created in three
ways only:

* a **fresh array** (`mkEmpty`, `replicate`, `range`, `mk`, `toArray`) is `own`;
* the **result of an in-place update** of an `own` array is `own` (the same buffer, still unique);
* a **constructor cell** is `con` only if built from owned parts that were handed over.

It is destroyed conservatively. Every use of a variable that is not a recognized read
(`size`, `get`, `uget`, `toList`, ...) removes it from the environment: passing it to an unknown
function, storing it in a constructor, applying it, capturing it in a closure, or using it as a
partial application. A variable used again after an operation is never handed over (`later` check).
Handing a variable to a callee transfers ownership only if it appears once among the arguments and
is dead afterwards.

Across functions, a parameter is `own` only if **every** call site passes an owned, dead value
(summaries are met over all call sites). Roots (called from outside), functions used as values and
partial applications get `top` parameters. Join-point parameters work the same way over all jumps.
A join point also takes its free variables as implicit arguments, in stable name order. Each
incoming jump supplies the ownership still available at that jump. If a captured variable is
also an explicit argument, both slots lose ownership. An intervening store in a constructor
also invalidates the capture. The tests `captureAlias` and `captureStored` exercise these two
cases. The stack benchmark exercises an unaliased capture across a read.
Only decisions from a stable pass are used. If the iteration budget expires while summaries
are changing, the analysis returns no in-place updates and no lazy-copy sites.

## Defence in depth

The analysis can be wrong; these limit the damage:

* Each in-place primitive checks that its array is the live version of its buffer and otherwise
  performs the persistent operation. This catches a stale array but **not** two live owners of one
  array. A version that a buffer copy was taken from (the persistent operations copy a buffer once it
  carries as many undo records as the array has elements) is marked, and the in-place primitives treat
  it as stale too.
* Modules with in-place updates are compiled with `-fno-cse -fno-full-laziness`, so GHC cannot merge
  two array constructions into one object or float one out to top level, which would manufacture
  two owners.
* Persistent operations are always correct, so any imprecision costs speed, not correctness.
* `set_option zempic.own false` turns the analysis off entirely.

## Typed element access

The ownership claim above is about aliasing. A separate, narrower claim covers the `W` primitives
(`arrUGetW`, `arrPushUW`, `arrUSetBUW`, ...), which read and write a `Word` element (`Nat` in word mode,
`USize`) with no box:

* The emitter picks a `W` primitive only when the element is a `Word` by the type of a value it can
  see: the declared type of a read outside `Array.mapMUnsafe`, the Haskell type of the value being
  written, or, for a read inside `Array.mapMUnsafe` (where the view as `NonScalar` hides the element
  type), a later use of the read as an argument that a primitive takes as `Nat`/`USize`. Lean's type
  checker makes the last two sound: such a use means the value is a `Nat` there.
* A `Word` write into a buffer of another element type (a `UInt8` array that `Array.map` turns into
  `Nat`s) first makes the buffer boxed, as the generic path does. `array_word_paths` checks it, and a
  deliberate bug (skipping that step) is caught.
* `Array.range` is a fresh array and is `own`.
* The `W` push and set primitives (`arrPushUW`, `arrSetUW`, `arrUSetUW`) and the `Word` readers are
  `INLINE`, not `NOINLINE` like the generic in-place primitives: the fast path (a live word buffer) must
  be visible to GHC to stay unboxed. The assumption "GHC does not duplicate or reorder them" therefore
  rests on the same things as for `arrSet`: strict `let`s, `-fno-cse -fno-full-laziness`, and
  `runRW#`/`unsafeDupablePerformIO` for the effect. Every path that is not the fast one is a `NOINLINE`
  function. The garden, the aliasing tests and the property tests (including stale and lazily shared
  versions) pass with it.

### Narrow integer elements

`UInt8`, `UInt16`, `UInt32`, `UInt64` (and `Char`, a `UInt32`) elements get the same treatment as `Word` ones:
`arrGetD32`, `arrGetI32`, `arrUGet32`, `arrPushU32`, `arrSetU32`, `arrUSetU32` and the 8, 16 and 64 bit
versions, and `arrSwapU{8,16,32,64,W}` for swaps.

* The emitter picks a narrow primitive only from the Haskell type it sees: the type of a read, or of the value
  written. It never does inside `Array.mapMUnsafe` (the view as `NonScalar` hides the element type), where the
  generic, deoptimizing write is used as before. A swap carries no element, so its variant is chosen from the
  array's element type; it is a speed choice only, because every swap variant falls back to the generic
  `aSwapU` unless the live buffer is of exactly its kind.
* Each in-line fast path matches a live buffer of its own kind. Everything else (a boxed buffer, an old
  version, a lazy handle, a buffer that is not the sole owner) goes to a `NOINLINE` function that uses the
  generic boxed operations, so ownership and persistence are decided in the same place as before.
* Bounds are one unsigned comparison of the index against the length, so a negative or huge `Int` is out of
  range. A `Word` index is passed as it is (`arrIx`); in exact mode, where `Nat` is a `Natural`, it is clamped
  first, because a `Natural` of 2^64 would otherwise wrap to 0. The property tests read at -1, `minBound`,
  `maxBound`, 2^63, 2^64 and 2^70, in both modes.
* The default of a read (`idxErr32` etc., the shared error value of `a[i]` with a proof) is never forced
  unless the index is out of range; the slow path takes it boxed and lazily. A first version forced it on the
  slow path and failed the new garden program; the property tests now read in range with a default that
  throws.
* `growRaw`/`growBoxed` copy a buffer with `copyMutableByteArray#`/`copyMutableArray#` and clear the tail. A
  deliberate bug in the copy length crashes the property tests.

## Hoisted buffers

A function may resolve an array's buffer once instead of at every access (`Zempic.Arr`, "Hoisted buffers";
`Emit.hoistPlan`). The raw accesses assume that the array's node (`Direct buffer count`) does not change while
the hoisted worker runs. The claim and why it should hold:

* The emitter hoists an array of function `f` only if the array is `Array e` with `e` of 8, 16, 32 or 64 bits
  (also `Char`), `USize`, `Bool` or, in word mode, `Nat` (each has an unboxed buffer kind); or `f` is Lean's
  in-place `Array.map` and passes the extra test of "Hoisted `Array.map` and read-only loops" below; and the array
  is a parameter `P` of `f`, or lies at a fixed path of field indices inside the loop-state cells (`MProd`,
  `Prod`) that `P` holds. The scan follows *aliases*: variables that are the array, or
  a cell holding it at a known path. They are `P`; the result of an in-place same-length update (`swap`, `set`,
  `uset`) of an alias that the analysis marked in place; the fields of an alias cell taken apart (`cases`, `proj`),
  at the right index only; a cell built (`MProd.mk`, `Prod.mk`) with exactly one alias among its fields; and a join
  point parameter that every jump fills with an alias at the same path. This is a fixpoint, repeated until nothing
  is added (a function whose aliases do not settle in 64 rounds is not hoisted).
* Every use of an alias is one of: a read (`size`, `get`, `uget`, `toList`) of the array itself; an in-place update
  marked in place; building or taking apart a cell; a jump to a join point whose parameter is an alias at the same
  path; or the last use on its path (passed to another function or a function value, stored, returned, jumped with
  to a parameter that is not an alias), after which no alias is used again on that path. A `push`, `pop`, a
  persistent update or a copy is the last kind, so it ends the raw accesses on that path; the next step goes back
  through the wrapper, which looks again. A closure that captures an alias, or a `cases` on the array itself,
  disables hoisting for the function.
* At least one update is marked in place (so the array is `own` at entry: the analysis gives a parameter, or a field
  of a cell parameter, that ownership only if every call passes an owned, dead array; the one exception is a function
  that never writes the array, see "Hoisted `Array.map` and read-only loops"), and either the function
  calls itself passing the array at the same path (a loop) or it reads or updates the array in place at three or
  more places (a step such as `qsortAux`'s median of three). The worker calls itself, and the copies of the
  function fixed to literals (`Emit.hsVariant`) call theirs, only when the call passes a cell holding the alias at
  the hoisted path; any other self call goes through the wrapper.
* Owned means no other reference exists, so no other code can reroot or copy the buffer, create a lazy handle on
  it (`aShare`) or mark it stale (count -1) while the worker runs; and the worker itself only reads and updates in
  place, which leave the node unchanged. A cell that holds the array is an alias, so a use of the cell is a use
  of the array; taking the cell apart yields aliases, never an untracked name for the array. An array held twice by
  a cell, or passed twice to a call, is not understood and is rejected (it is also never marked in place, since
  the analysis gives up ownership of a value used twice).
* The wrapper checks at run time that the node is `Direct` of the expected kind with count >= 0. A lazy handle, an
  old version, the source of a copy and a boxed buffer all fail the check and run the ordinary code, so a wrong
  static verdict is caught for those states. It is not caught if two live owners share a live buffer, as for the
  ordinary in-place primitives. A path in a cell is read with a loosely typed `case` (a cell has the same layout
  whatever its type arguments are); a wrong path would read a field that is not an array and crash, never
  silently use another array.
* Only the in-place primitives are replaced by raw ones. A persistent operation on the array stays persistent.

Testing: `tests/PropTests.hs` `arrHoisted` (all four widths and `Word`) and `arrHoistedBool`: raw reads, sets and
swaps against a list model at indices -1, length, `maxBound`, `minBound` and in range; a default that must not be
forced in range; a lazy handle, an old version, the version a copy was taken from (one of 401 along a chain with
copies) and a boxed buffer must not be hoisted. Deliberate bugs in the runtime were all detected: for the four
narrow widths, hoisting ignores the stale mark, swap bound off by one, read without a range check, write without a
range check (crash), hoisting a lazy handle; for the `Word` and `Bool` buffers, an off-by-one in the read, an
inverted or unchecked `Bool` read, the stale mark ignored for either, and a `Word` buffer accepted as `Bool`.

Garden programs for the emitter's scan (`hoist_*`). Each one builds its array by pushes and starts its loops at a
value that is not a literal. Both matter: an array made by `map` keeps its source's boxed buffer, so the wrapper's
check fails and the hoisted loop never runs (the older `hoist_set_*`, `hoist_shared_*` and `hoist_escape_*` built
their arrays that way and ran the ordinary code only, which was found by counting calls of the hoisted workers;
they now push), and the unroller runs the first 16 iterations of a loop with a literal start on the ordinary code,
after which the array is a lazy handle and the check fails. A passing answer does not show that the hoisted
worker ran, so `tools/hoist_count.py` wraps every `_h` worker in a counter, and `python3 tools/hoist_count.py
--check` (part of `tests/run.sh`; `GARDEN_SET=ci` checks a subset) fails when a program meant to hoist reports
zero calls or one meant to run as ordinary code reports any. Programs are `hoist_*_{uint8,uint16,uint32,uint64}`
unless noted, plus `usize`, `nat` (word mode) and `bool` for the loops that apply to them.
`hoist_qsort_*`, `hoist_set_*`, `hoist_shared_*` (all widths) and `hoist_cell_loop_*`, `hoist_cell_two_*`,
`hoist_cell_second_*`, `hoist_cell_move_*`, `hoist_cell_movejp_*`, `hoist_cell_jpok_*` (UInt8, Nat) cover the loops
that should hoist. The others are loops that look hoistable (they update in place) and also do one thing that must
end the raw accesses, and each must run as the ordinary code:

* `hoist_push_*`, `hoist_cell_push_*`: push, then read the new last element and an index that exists only after
  the push; push in one branch of an `if`.
* `hoist_pop_*`, `hoist_cell_pop_*`: pop, then read just past the new end (must give the default).
* `hoist_persist_*`, `hoist_cell_persist_*`: a persistent update of an array that is read afterwards, directly and
  through a helper.
* `hoist_fnarg_*`, `hoist_closure_*`: the helper is a function value; a closure captures the array, then it is
  updated. `hoist_cell_call_*`: the state's array is handed to a helper, and the loop goes on with the result.
* `hoist_join_*`, `hoist_cell_join_*`, `hoist_cell_jpshare_*`: the array, or a cell holding it, reaches a join
  point as a free variable and as the argument its parameter takes, and the parameter is updated while the array is
  read; one jump passes a different array.
* `hoist_twice_*`, `hoist_cell_twice_*`: the loop hands the same array on as two of its parameters, or twice in
  one cell. (`hoist_twice_*` does hoist its first iteration: the self call is the only place the array is passed
  twice, and it goes through the wrapper, which sees a lazy handle.)
* `hoist_misc_*`: append, extract and swap in the loop. `hoist_match_*`: the array is taken apart with a pattern.
* `hoist_escape_*`: the loop is also used as a value.
* Programs where two arrays of the same type travel together and a mistake about which field is the hoisted one
  reads or writes the wrong buffer: `hoist_cell_two_*` (their roles swap), `hoist_cell_second_*` (the hoisted array
  is the second field), `hoist_cell_move_*` and `hoist_cell_movejp_*` (the array moves to the other field between
  iterations, unconditionally and through a join point), `hoist_cell_jppath_*`.

Mutation testing of the scan (`Emit.hoistInfer`, `hoistCheck`, `hoistPlan` and the emitter's use of them), 22
deliberate edits, each built and run against every `hoist_*` program (UInt8, `Nat`, `Bool` variants and the
programs `tools/hoist_count.py` lists) at `-O1`, then reverted. Killed by a wrong answer:

| Mutation | Killed by |
|---|---|
| `push` treated as length-preserving (listed with the in-place updates) | `hoist_push_*`, `hoist_cell_push_*`, `hoist_shared_*`, `hoist_cell_second_*` |
| `pop` treated as length-preserving | `hoist_pop_*`, `hoist_cell_pop_*` |
| the in-place requirement dropped (a persistent update joins the aliases; both passes) | `hoist_persist_*`, `hoist_cell_persist_*`, `hoist_cell_jpshare_*`, `hoist_match_*` |
| a jump that hands the array on no longer ends the raw accesses | `hoist_join_*` |
| the `ok` flag ignored (all of the refusals at once) | `hoist_join_*`, `hoist_cell_jpshare_*` |
| the array allowed twice in the loop's own call (`both a a`) | `hoist_twice_*` |
| the loop's own call taken as a loop call whatever field of the cell holds the array | `hoist_cell_move_*` |
| a join point parameter is an alias if any jump fills it with one (instead of all) | `hoist_push_*`, `hoist_cell_push_*`, `hoist_cell_jppath_*` |
| a join point parameter is an alias whatever field of a cell its jumps put the array in | `hoist_cell_movejp_*` |

Killed because a loop stopped hoisting (every answer stayed right; `tools/hoist_count.py --check` fails):

| Mutation | Found by |
|---|---|
| the field of a cell taken apart is taken from the wrong place | `hoist_cell_second_*` report zero hoisted calls |
| the aliases are computed in one pass, not to a fixpoint (with the guard that refuses an unsettled function) | `hoist_qsort_*`, `hoist_set_*`, ... report zero calls |
| the `loops or three accesses` guard dropped (a performance guard; nothing wrong is hoisted) | the programs that must run as ordinary code report calls |

Survived, and why they cannot be observed:

* A call that receives the array, or a call of a function value with it (`g a`), no longer ends the raw accesses.
  Not observable: the call site makes the array a lazy handle (`arrShare`) whenever the array is used again
  after the call, and a lazy handle copies on its first write, so the callee cannot change the buffer the
  worker reads; and when the call is the array's last use, nothing reads it afterwards. After such a call the
  analysis also cannot mark a later update of that array in place, so no raw write follows. The check is a
  second line of defense behind the call-site sharing.
* A closure that captures the array (`.fun`) no longer disables hoisting. Not reachable: local functions are
  lambda-lifted before the emitter runs, so a capture is a partial application of a lifted function (a call
  that receives the array, the case above), and no garden program emits a local function. The `.fun` branch
  of `hoistCheck` is dead code kept for the other pipeline stages.
* A `cases` on the array itself no longer disables hoisting. Not reachable: a pattern on an array compiles to
  `Array.toList`, a read (`hoist_match_*`); `Array` has no constructor case in the code that reaches the emitter.
* The projection rule: any field of a cell taken apart with a projection (`proj`), not only the array's, is an
  alias. Not reachable: Lean turns the projections of structures into `cases` before the code reaches the
  emitter (no `proj` of a structure appears in the generated code of any of the 219 garden programs). The rule is
  kept because ignoring a projection would leave an untracked name for the array.
* A cell built with the array in two fields is accepted: by the field count alone, by the conflict check of the
  alias map alone, or by both together. Not observable: an array held twice is never marked in place by the
  analysis (it gives up ownership of a value used twice), and a hoist needs one in-place update of an alias.
  Each of these is a second line of defense; removing all three still gives no wrong answer.
* The array allowed twice among the arguments of a read or an update (`hoistSimple`). Not observable: no
  `Array.*` primitive takes the array twice.
* The aliases computed in one pass with the guard removed. Not observable: a variable is only missed when it
  derives from a join point parameter that a later jump fills, and any such variable is dead where a second name
  of the array is live (the analysis does not update in place an array that has two live names).
* The `loops` requirement dropped (and the three-accesses alternative with it). A function without a loop,
  hoisted anyway, is correct and only wastes the wrapper; the guard is a performance one, so no output can
  differ. It is checked by the programs `tools/hoist_count.py` expects to run as ordinary code.

The earlier note here that two emitter mutations (`push` as length-preserving, and the in-place requirement
dropped) went undetected is superseded: the first was not caught because the old garden programs never ran a
hoisted loop at all, and no old program pushed in a loop whose array stayed hoistable. Both are now killed.

## Hoisted `Array.map` and read-only loops

Two more kinds of function resolve the buffer once (`Emit.hoistPlan`). Both use the scan above (aliases, uses, the
run-time check of `aHoist*`); each adds one condition and one proof.

**Lean's in-place `Array.map`** (`Array.mapMUnsafe`'s loop). It views the array as `Array NonScalar` and stores
results of any type, so nothing in its type says what the buffer holds, and the runtime had to make a buffer boxed
before a write of another type (`aDeopt`), which changes the array's node. The hoisted worker must never do that.
So the hoist is allowed only if every write to the array in the function is an `Array.uset` of a value the emitter
typed as a `Word` (`hoistMapWords`) and every read is a `Word` read. The wrapper's check then admits only a `Word`
buffer (`aHoistW`), a `Word` written into a `Word` buffer leaves the buffer a `Word` buffer, and the worker only
reads slot `i` and then writes slot `i` of the buffer it holds. Any other buffer (a `UInt8` buffer mapped to
numbers, a buffer of pairs, a boxed one) fails the check and runs the ordinary code. The extra condition on reads
is a performance guard: a map over pairs passes every other condition, and the check would fail at every step.

**Functions that never write the array** (`fold`, `any`, `all`, `contains`, loops written by hand). They have no
in-place update to show that the array is unshared, and the array may well be shared: the caller keeps it, or an
older version of it exists. Reading the buffer raw is still sound if nothing can change the array's *node* or the
buffer's contents while the worker runs. That needs no ownership, because the node is `Direct` with count >= 0 at
entry (checked at run time) and only four things change a live node or its buffer: a persistent update of the array
or of a version of its family (the new version takes the buffer and the array becomes a `Diff`), an in-place update
(an owner), a read of an older version of the family (it reroots the buffer), and a copy (it marks the node stale,
which leaves the contents alone). `hoistReadOnly` therefore accepts a function only if it calls nothing but: itself,
passing the array on at its place; reads (`size`, `usize`, `get`, `uget`, `toList`) of the array itself; the cell
constructors; and constants whose root is `Nat`, `Int`, `UInt8` .. `UInt64`, `USize`, `Bool`, `Char` or `Float`, on
arguments that are not the array. It has no function value call, no local function, and no operation on any other
array (another array could be an older version of this one: reading it reroots the buffer, and pushing to or
writing it is a persistent update). Then nothing that runs during the loop can do any of the four, and the buffer
the worker holds stays the array's contents. The worker of such a function is named `_hr`, so
`tools/hoist_count.py` counts it apart from the workers that write.

Testing: the garden programs `hoist_map_nat` (owned and shared sources, a closure that reads the source while it is
mapped, a map of a persistent update, a map of a map), `hoist_map_mixed` (maps that change the element type or start
from another buffer kind, and must not hoist), `hoist_fold_nat` (fold, `foldr`, `any`, `all`, `contains` and a
hand-written loop over arrays that are shared and later changed) and `hoist_fold_alias` (loops that must not read
raw: the body reads an older version of the array, pushes to it, accumulates into an array derived from it, reads
a second array, or calls a function value that updates the array persistently). `tools/hoist_count.py --check`
requires the first and third to run hoisted workers and the other two to run none. The property test
`arrSetBW` runs `arrUSetBUW` (the map's write and its in-line fast path `aSetUWBF`) against a model on a live
buffer, a lazy handle, the version a persistent update was made from, a version in a chain of 70 updates whose buffer
was copied away (count -1), and indices -1, the length and `maxBound`, with a collection after each stray write and a
check of the buffer's size word.

Mutation testing of the new logic, 18 edits, each built and run against the four garden programs above, `array_funcs`,
`array_word_paths` and the older `hoist_*` programs (the runtime edits against `tests/PropTests.hs` as well), then
reverted:

| Mutation | Result |
|---|---|
| read-only scan accepts any constant, not only scalar ones | killed: `hoist_fold_alias` gives a wrong answer |
| read-only scan accepts any `Array.*` constant | killed: `hoist_fold_alias` |
| read-only scan accepts a call of a function value | killed: `hoist_fold_alias` (`sumWith (poke a1)`) |
| the read-only scan not applied at all | killed: `hoist_fold_alias` |
| the read-only worker named `_h` like the others | killed: `tools/hoist_count.py --check` (`hoist_fold_nat` reports no read-only calls) |
| `aSetUWBF` writes a version whose count is -1 | killed: `arrSetBW` (a chain keeps its contents) |
| `aSetUWBF` writes a boxed buffer whose count is -1 | killed: `arrSetBW` |
| `aSetUWBF` writes the wrong slot of a boxed buffer | killed: `arrSetBW` |
| `aSetUWBF` without the range check | killed: `arrSetBW` (the buffer's size word is overwritten, and the run crashes) |
| `arrUSetBUW` returns its argument when the fast path declined | killed: `arrSetBW`; `hoist_map_nat`, `hoist_map_mixed`, `array_word_paths` give wrong answers |
| the hoisted map's write goes to slot `i + 1` | killed: `hoist_map_nat`, `array_funcs` |
| `aSetUWBF` checks only `i >= length`, not `i < 0` | killed in three of the four seeds tried (the run crashed on a write at index -1); one seed passed, so it is weaker than the others |

Survived, and why:

* The scan of a call of a local function (`.fun`) in `hoistReadOnly` allows it. Not reachable, as for `hoistCheck`
  above: local functions are lambda-lifted before the emitter runs.
* A constant is accepted with the array among its arguments if it is scalar. Not observable: no scalar constant takes an array.
* `hoistMapWords` accepting every write (a `UInt8` or `Bool` value into the array). Not observable in the
  output: the map reads each slot immediately before it writes it, so the stale buffer the worker keeps reading is
  still right, and the write goes to a new boxed buffer through the ordinary primitive. It does break the rule that
  the worker never changes the node, so the check stays; it is a second line of defense.
* The condition that every read of a mapped array is a `Word` read dropped (not run; by inspection a performance
  guard only: the pair-map hoist then exists but its check fails at every step).
* A bang pattern on `Any` parameters as well as `ZNat` and `Word` ones: survived the nine garden programs it was run
  against (not the whole garden). It is not shipped: an `Any` parameter can hold a lazy value, which the bang would force.
* `aSetUWBF` with `i > aLen arr` instead of `i >= aLen arr` (a write one slot past the end, into the buffer's spare
  capacity). Equivalent: that slot is never read before a push writes it.

One more finding: with `-fno-cse` (which the generated modules use) an inlined function that pattern-matches on `Arr`
and returns it rebuilds the record, so an in-line write that returns its array allocated 24 bytes per element (48 MB
at n = 2e6). `arrUSetBUW` therefore decides in line whether the write was done and returns its own argument.

## Assumptions the claim depends on

* **Single thread of use.** Arrays are mutable buffers behind `unsafeDupablePerformIO`; two threads
  using one array concurrently are not supported.
* **GHC does not duplicate work or reorder effects of the primitives.** The in-place primitives are
  `NOINLINE`, the module is compiled without CSE or full laziness, and every `let` is strict. A
  future GHC optimization that duplicated an application of an in-place primitive would break this.
* **LCNF variables are unique within a function.** (They are not unique across functions; results
  are keyed by function and variable. A bare-variable key once caused a real bug.)
* **Lean's compiler preserves the aliasing the analysis sees.** The analysis runs on the mono-phase
  LCNF that is actually emitted, so later Lean passes cannot reorder it.

## Testing

* `examples/Aliasing.lean`: 15 programs that update arrays while other references are live (reads
  after updates, a function called by one caller that keeps the array and one that does not,
  identical constructions, closures, structures, lists, nested arrays, join points merging old and
  new versions, loops that keep a snapshot). Each is compared with native Lean at 8 sizes.
* **Mutation testing of the analysis.** Five deliberate bugs, four detected:

  | Deliberate bug | Detected |
  |---|---|
  | in-place update ignores later uses of the array | yes |
  | ownership handed over though the caller still uses it | yes |
  | partial application keeps ownership of its arguments | yes |
  | constructor application keeps ownership of the stored array | yes |
  | closure capture ignored for a local function (`.fun` node) | **no** |

  The last guards a case Lean's compiler never produces here (closures are lambda-lifted into
  partial applications, covered by another rule), so no test reaches it. It stays as defence.
* `tests/PropTests.hs`: random operation sequences on persistent and in-place arrays, including
  in-place operations applied to stale versions, compared with a list model at every step.
* `tools/fuzz.py`: random Lean programs with loops, forks and snapshots, compared with Lean. It is a
  broad net and not a sharp one: of three deliberate bugs it caught two, each in only a few percent
  of seeds, and missed "ownership handed over though the caller still uses it" entirely. The targeted
  tests catch all three.

## Known imprecision (safe, but costs speed)

* Tracking of nested constructor cells stops at depth 12; beyond that an array is treated as shared.
* Two arrays built by the same expression are one array after Lean's CSE and are never updated in place.
* A fork where any predecessor loses ownership can make the loop-carried array shared for the whole loop.
* Some read patterns (for example `getD` combined with a size test in the same loop body) make one
  update persistent that could have been in place.

## What would make this stronger

* Prove the analysis sound in Lean against a small formal semantics of LCNF with reference counts.
  This is the real fix and is substantial work.
* Run the generated programs under a dynamic checker that counts references, and compare with the
  static verdicts.
* Differential fuzzing: generate random Lean programs that use arrays, and compare Lean against the
  Haskell output.

Until then, treat in-place array updates as the one part of leanzempic whose correctness rests on
testing rather than on construction, and keep `zempic.own false` in mind when debugging a wrong result.

## Byte-array slice copying

`Zempic.Proofs.sliceModel_eq` proves that clipping source and destination
offsets, shortening the copy to the available source bytes and concatenating
prefix, copied bytes and suffix agrees with the Lean 4.36 definition of
`ByteArray.copySlice` for all arrays, offsets, lengths and capacity flags.
The flag affects allocation policy and the model observes only the bytes.

`sCopyBytes` in `runtime/Zempic/Str.hs` implements that layout with a fresh
buffer for nonempty copies. Even overlapping slices of one buffer have
snapshot semantics. A zero-length copy returns the previous version.
The code assumes 64-bit indices, valid runtime buffers and allocation success.
The Lean theorem covers the array model. Pointer arithmetic, raw memory copies,
the generated bindings, the FFI and GHC remain trusted.

`python3 tests/translation.py` exercises 4,096 deterministic inputs against
a separate Python bytes model. It checks compiled Lean, automatic overflow
fallback and the exact backend. A smaller result also calls the word backend
directly. The larger result encodes the original inputs, intermediate updates,
a slice followed by append and two equality tests. The finite comparisons
provide evidence about the executable implementation. They do not establish
a general translation theorem.

## Checked arithmetic and the ownership guard

[Arithmetic.lean](Zempic/Arithmetic.lean) models the low 64 bits and the
carry or high half used by checked addition and multiplication. It also
models saturating subtraction and the zero-divisor behavior of division and
remainder. `Expr.correct` proves that a successful word evaluation agrees
with Nat for every expression in this fragment. `Expr.with_fallback` proves
agreement when a rejected expression is recomputed exactly, including when
only an intermediate value overflowed. GHC primops, the printer and exception
handling remain trusted. `natCompare` in the property tests checks actual
Haskell operations against an Integer oracle.

[Own.lean](Zempic/Own.lean) uses `canUpdate` at the destructive update site.
`canUpdate_spec` characterizes acceptance and `update_preserves_live` proves
the heap frame property for a write under the incoming uniqueness invariant.
This does not establish the invariant for every LCNF path or the correctness
of the full analysis. The assumptions above still apply, including to direct
boxed bucket reads and writes. These check bounds and node representation,
and writes require a nonnegative ownership marker before taking the fast path.

### Mixed join arguments and buffer lifetime

If one jump hands the tracked buffer to two parameters and one of those
parameters can also receive another array, a persistent write through that
parameter can invalidate the direct buffer used by the other. Checking just
the free variables of the join missed this case in `hoist_join_bool`.
The emitter now rejects hoisting when a mixed jump forwards the buffer
more than once. A recursive call that gets a lazy copy in the tracked slot
must also recheck the buffer through the ordinary wrapper. CI checks both
the observable results and the absence of the unsafe fast worker.

### Ownership across incoming edges

[OwnershipProofs.lean](Zempic/OwnershipProofs.lean) tracks array ownership
at paths of constructor names and field indices. The compiler uses the same
total `AV.meet`, `AV.cap`, `meetOpt`, `handOver` and `captureValue` definitions
as the proofs.

* `meet_sound` requires a retained array claim to exist on both inputs.
  `cap_sound` shows the nesting limit cannot introduce a claim.
* `all_incoming` extends this result to an arbitrary list of slot updates.
  `join_transfer` shows every supplied variable occurs once, is dead after
  the jump and gives up its claim as a capture.
* `join_preserves_live` proves a write through a merged array parameter
  leaves the caller's live cells unchanged, assuming the caller's initial
  ownership facts exclude sharing with distinct live variables.

The list covers the edges supplied to the fold. Completeness of the LCNF
walk, liveness through closures, initial heap uniqueness, and correspondence
between emitted Haskell and this heap model remain proof obligations.

### Array histories and field access

[FlowProofs.lean](Zempic/FlowProofs.lean) checks the following properties.

* `closure_spec` characterizes the environment after removing a set of captures.
  The set must include every actual capture.
* `shared_projection` removes the projected claim from both the result and
  the still-live parent. `invalid_projection` discards both claims on a
  known constructor with an out-of-range field.
* `roundtrip_origin` traces a nested claim through constructor creation
  and projection to one argument. That argument occurs exactly once and
  is dead after construction. The parent is dead after projection.
* `History.separated` starts from arbitrary parameter aliases and an empty
  ownership environment. For finite sequences of allocations, captures
  and approved destructive updates, every tracked live root has a location
  distinct from every other live root. `History.frame` therefore derives
  preservation of each surviving root's value without assuming initial
  uniqueness. The model uses the compiler's `bindOwned`, `forgetCaptured`
  and `canUpdate` functions.

This induction assumes fresh allocations, fresh result identifiers and
accurate sets of live roots. The model treats locations as opaque. It
does not derive reachability through nested heap objects or suspended calls.
The separate constructor and join theorems do not establish that every
LCNF execution induces such a history. A complete compiler proof also needs
semantics for the target and a correspondence proof for emitted operations.

## Arithmetic translation

[Translation.lean](Zempic/Translation.lean) proves `Expr.translation` for every
closed tree of natural literals, addition, saturating subtraction, multiplication,
division and remainder. It uses the compiler's `primitive?`, `natLiteral` and
`apply` on fully applied, typed operands. Changing a primitive name, its argument
order or the relevant call syntax can break the proof.

The theorem gives two target syntax trees. Their rendered strings and result
types equal the fragment printer's outputs. In the target model, running the
word tree and retrying the exact tree on overflow gives the source value.
[Printed.lean](tests/Printed.lean) exercises those strings with GHC.
[nat_translation.py](tests/nat_translation.py) separately exercises the normal
compiler, using a Python oracle and compiled Lean on the same inputs.

The model starts with `Checked.Expr`, not arbitrary Lean declarations. Its
printer composes the production helpers directly. Proving the complete
translation requires connecting LCNF bindings, closures, control flow,
recursion, specialization and mutation to target semantics, and validating
the runtime and generated modules against those semantics. In particular,
the theorem assumes the modeled primitive meanings and overflow handling.
It does not formalize GHC parsing, optimization or execution.

### Large shifts

The former exact runtime narrowed a Natural count to a signed Int before
shifting. For example, a right shift of 17 by 2^64 returned 17 on a 64-bit
host. The runtime now splits large right shifts into representable steps
and stops at zero. `shiftChunks_correct` proves this algorithm for arbitrary
naturals. A left shift of zero always returns zero. For nonzero inputs an
unrepresentable left shift fails explicitly rather than returning a wrapped
answer. Computation still requires sufficient host memory.

## Recursive loops with array captures

[Captures.lean](Zempic/Captures.lean) describes uses of a variable in Lean's
pure LCNF. The rules cover callee and argument positions, projections,
continuations, nested functions, branches, local join points, jumps and
returns. `Uses.live` proves that the production `fvCode` traversal includes
each witnessed variable, assuming the supplied outer join summaries cover
the jumps marked by the witness. The local join rules propagate uses through
the join body and actual jumps. `capture_blocks_update` and
`later_blocks_update` rule out destructive updates for witnessed captures
and later uses that need no assumptions about outer jumps. These are
one-way safety results. They do not show that every runtime reference has
a syntactic witness.

[Execution.lean](Zempic/Execution.lean) models the logical contents of a
buffer and the four undo records used by `Zempic.Arr.rerootN`. A successful
path of writes, pushes, pops and swaps creates an inverse path. Following
it restores the original elements and the original records. Invalid records
are rejected. This describes internal records, distinct from the public
array operations that can ignore out-of-bounds requests.

The source loop closes over a fixed immutable array. The target stores
the current array and a path back to the snapshot. Each recursive step
reads the snapshot, restores the current version and performs at most one
edit. `captured_loop` proves equal results for every initial array, state,
pure step function and fuel bound. It includes early returns, invalid
edits and timeouts. Both machines use the same step function. The proof
covers this recursion scheme and one captured version, leaving general
higher-order calls, arbitrary recursive groups and code generation open.

[The integration test](tests/captured.py) exports both sides of the theorem
and compares their checksums against a tuple-and-list model. A separate
[Haskell driver](tests/CapturedRuntime.hs) executes the same edit schedule
using the runtime and checks all elements of both versions after every
step. CI covers 42 inputs, including zero iterations and 512 edits.
The runtime's physical representation, allocation, copying thresholds,
unsafe casts, and GHC evaluation still rely on testing and review.

## Higher-order core

[HigherOrder.lean](Zempic/HigherOrder.lean) defines a small strict language
of naturals, case analysis, unary functions, application and global calls.
Global bodies can refer to each other without a termination condition. A
closure can capture functions and other closures, escape its defining
scope and be called later. Source variables count backwards from the
newest binding. Target variables name slots from the oldest binding.

* `simulation` covers every source expression, environment, global table
  and evaluation depth. The environments have opposite orders. A call
  restores the defining environment before binding its argument.
* `returns_iff` proves equality of observable natural results in both
  directions. `divergence_iff` treats divergence as exhausting every finite
  depth bound. An invalid application has its own result. `unguarded`
  checks one unconditional recursive cycle at every depth.
* `no_stuck` rules out invalid application, unbound slots and inspecting
  functions as numbers for typed closed terms with well-typed globals.
  It assumes the typing derivations. The production decoder supplies a derivation for each
  accepted body. Global and input types remain hypotheses.

[HigherOrderPrint.lean](Zempic/HigherOrderPrint.lean) checks the surface
syntax of the core printer. It shares the production `closureLet` and
`zapArg` helpers. `zap_spine` checks the normal printer's entire fold over
typed arguments, including their order and boxing. It assumes the supplied
type tags are correct.

[The regression](tests/higher_order.py) compares nine probes on 129 inputs
with a Python oracle. It executes the two interpreters, compiles the printed
core with GHC, and runs independently written Lean functions through native
Lean and ordinary automatic and exact exports. With the typed path disabled the generated
workers must exercise nested `zap` calls.

The theorem is about the core translation. It does not establish a mapping
from arbitrary Lean LCNF to this core or prove that the Haskell text parses
and executes as modeled. GHC evaluation, the representation assumptions in
`zo`, `zu` and `zap`, and mutable runtime storage still rely on review and
testing. In particular, a typed call in the model does not prove the safety
of an arbitrary use of Haskell's `unsafeCoerce`.

## Production typed core

[`#zempic`](Zempic/Emit.lean) tries the [decoder](Zempic/Bridge.lean)
on monomorphic declarations returning Nat that start with a local call
or a recognized zero test. It accepts Nat parameters and curried callbacks
from Nats to Nat, literal bindings, local applications, unary Nat globals
and the compiler's zero/predecessor branches. Unrecognized instructions,
failed type checks and exhaustion of the 128-level decoding budget return
control to the ordinary emitter. This budget limits syntax depth only.

A successful plan contains a typing derivation for the decoded expression.
Its `code` field runs the same slot translation used in the simulation proof.
The renderer turns immediate lambda applications into strict lets. It uses
ordinary Haskell application and converts boxed callbacks at entry with
`zu`. The mutual recursion regression checks both workers for casts.

[WordBridge](Zempic/WordBridge.lean) models Nat as UInt64 and closures as
code with a saved environment. `unpack_env` proves successful packing
preserves every slot, including nested captures. `word_correct` relates
each completed word evaluation to the exact evaluator. `auto_correct`
includes retry on oversized inputs or literals. `plan_correct` combines
this with the translation theorem. For well-typed linked definitions and
matching inputs, at every fuel bound the decoded term and automatic model
return the same natural number or both time out.

The proof starts at the decoded expression and ends at the target model.
The LCNF recognizer, name resolution, rendering, GHC's boxed function ABI,
exception handling and mutable storage remain trusted. The regression also
runs decoded compiler bodies on 258 inputs across the mutual pair and tests
callback arithmetic across the word boundary in GHC with both emitters.

## Runtime boxing checks

[The ABI check](tests/runtime_abi.py) compiles polymorphic expressions
against the actual runtime at GHC 9.14.1 `-O2` with Core Lint. A test-only
[plugin](tests/abi/CheckABI.hs) inspects the final optimization pass.
After following local aliases, the right-hand sides must be exactly
identity, application of the supplied function to the supplied arguments
in order, or projection of the second operand for both marker helpers.
Extra casts, cases and calls fail the check. A deliberately reversed
two-argument call must typecheck and fail this specific check.

These are compiler checks of seven [compositions](tests/abi/Laws.hs) where
producer and consumer are visible together. They rely on GHC's optimizer
and Core representation. They do not prove that an arbitrary stored
`Any` is unpacked at its original type or that an aliased mutable buffer
has a unique writer.
