# Checking termination on all 1,658 TPDB standard string systems

[Lean checker and proof](Full.lean) · [Handwritten Haskell](FullMain.hs) · [Benchmark and reference](full.py)

## 846 certified systems across 1,658 competition problems

![Single-threaded certificate checking](benchmark.png)

Coverage passed 50% with 21 new termination proofs and six new loops.
All 819 previous decisions were preserved. Each of seven measured rounds
gave exactly 27 new acceptances. All three engines matched the independent
reference and replayed all 846 witnesses individually against the original
XML. Of the 1,658 systems, 733 terminate, 113 admit a loop and 812 remain
undecided by this portfolio.

| Family | Previous | Certified now | Systems |
|---|---:|---:|---:|
| ICFP_2010 | 375 | 395 | 595 |
| Secret_07_SRS | 5 | 9 | 21 |
| Waldmann_07_size12 | 74 | 76 | 346 |
| Zantema_04 | 71 | 72 | 127 |

### Two-direction scoring

The new terminal stage `D n m e c k h d` supplies an alphabet size, then
two machines with state counts `m` and `k`. Each machine has a row-major
transition table and a nonnegative cost table, each written as a comma-separated
list. The first machine reads forward and the second reads backward.
The [proposal generator and Python reference](dual.py) try permutations
of a block pattern. For example, nineteen systems have rules of the form
`0121 → 1211(012)ᵏ` in indexed notation. The same pair of machines works
for all nineteen, with every rule checked separately. A longer block also
works on ICFP_2010/40093.xml.

[Dual.sound](Full.lean) orders words by the pair of scores on a padded
word. For each rule the checker adds every possible left and right neighbour
and considers all starting states. The forward machine must exit in the same
state on both sides and its score cannot increase. On a tie the reverse
machine must also preserve its exit state and decrease strictly. Matching
exit states ensure the rest of the context contributes equally in each
required comparison. The proof lifts the comparison through arbitrary
contexts and uses the well-founded lexicographic order on pairs of natural
numbers. Padding handles rewrites at the ends of a word. The [handwritten
Haskell checker](FullMain.hs) uses a separate list traversal.

The [loop search](loops.cpp) stores queue indexes in a hash table and
compares both words on collisions. Deeper bounded searches run in both
directions. Every reverse trace is mirrored back before replay.

### Serial checking times

Apple M3, Lean 4.36.0 and GHC 9.14.1 with `-O2`. One warmup preceded
seven measured rounds with rotating engine order. The combined row is
the median of the round totals. Discovery, parsing and startup are excluded.
Leanzempic ranged from 248.03 to 348.36 ms. This run includes new
checker code and new inputs, so it cannot isolate compiler performance.

| Median (ms) | Native Lean | Leanzempic | Handwritten Haskell |
|---|---:|---:|---:|
| Additive | 91.89 | 22.06 | 195.36 |
| Polynomial | 476.75 | 54.29 | 511.82 |
| Triangular matrix | 208.97 | 54.78 | 425.47 |
| Dependency pairs | 209.71 | 47.97 | 420.63 |
| 2D plans | 46.97 | 15.07 | 96.57 |
| Extended plans | 287.84 | 44.91 | 238.62 |
| Targeted plans | 159.47 | 36.21 | 194.49 |
| Loop checks | 6.63 | 0.38 | 1.05 |
| Combined | 1,488.73 | 273.67 | 2,100.06 |

### New certificates

| TPDB system | Evidence |
|---|---|
| ICFP_2010/25731.xml | dual |
| ICFP_2010/26069.xml | dual |
| ICFP_2010/26103.xml | dual |
| ICFP_2010/26123.xml | dual |
| ICFP_2010/26130.xml | dual |
| ICFP_2010/26186.xml | dual |
| ICFP_2010/26226.xml | dual |
| ICFP_2010/26291.xml | dual |
| ICFP_2010/26683.xml | dual |
| ICFP_2010/27030.xml | dual |
| ICFP_2010/27131.xml | dual |
| ICFP_2010/27134.xml | dual |
| ICFP_2010/27213.xml | dual |
| ICFP_2010/27235.xml | dual |
| ICFP_2010/27280.xml | dual |
| ICFP_2010/28293.xml | dual |
| ICFP_2010/28464.xml | dual |
| ICFP_2010/28643.xml | dual |
| ICFP_2010/28838.xml | dual |
| ICFP_2010/40093.xml | dual |
| Secret_07_SRS/num-514.xml | loop |
| Secret_07_SRS/num-515.xml | loop |
| Secret_07_SRS/num-521.xml | loop |
| Secret_07_SRS/num-527.xml | loop |
| Waldmann_07_size12/size-12-alpha-3-num-338.xml | loop |
| Waldmann_07_size12/size-12-alpha-3-num-90.xml | loop |
| Zantema_04/z047.xml | dual |

## 819 certified systems across 1,658 competition problems

The search added **eight termination proofs and seven nontermination loops**.
Coverage rose from 804 to 819 (49.40%). All 804 earlier decisions were
preserved. The three implementations agreed with the independent reference
in all seven rounds. Comparing the 92,848 masks with the preceding run
showed exactly 15 new acceptances in each round. All 819 witnesses also
passed individual replay against the original XML in every engine.

| Family | Previous | Certified now | Systems |
|---|---:|---:|---:|
| Bouchare_06 | 11 | 14 | 18 |
| ICFP_2010 | 374 | 375 | 595 |
| Secret_05_SRS | 1 | 2 | 16 |
| Secret_06_SRS | 2 | 4 | 39 |
| Secret_07_SRS | 2 | 5 | 21 |
| Trafo_06 | 9 | 10 | 33 |
| Waldmann_07_size12 | 72 | 74 | 346 |
| Zantema_04 | 69 | 71 | 127 |

The [supplemental search](supplement.py) asks Z3 to choose transitions,
costs and continuation bounds together for small automata. It also tries
fixed memory and factor states. These approaches yielded seven proofs.
State minimization reduced the four larger
automata from 169 states in total to 94. The checker revalidated the new
transition tables and continuation bounds. A second [matrix search](tune.cpp) with smaller coefficient bounds certified
ICFP_2010/142150. The [loop search](loops.cpp) limits endpoint lengths to
explore deeper derivations within a fixed queue. It can skip independent
steps left of the previous edit and try reversed rules. Mirroring a trace
reverses each word and swaps the contexts before exact replay. A failed
search leaves the system undecided.

### Single-threaded checking times

Apple M3, Lean 4.36.0, GHC 9.14.1 with `-O2`. One warmup preceded seven
rounds with rotating engine order. The combined row gives the median of
the round totals. Timings exclude search, parsing and startup. Leanzempic
ranged from 298.84 to 379.17 ms. The target and loop inputs changed
since the previous run, so timing differences cannot isolate compiler effects.

| Median (ms) | Native Lean | Leanzempic | Handwritten Haskell |
|---|---:|---:|---:|
| Additive | 91.75 | 28.34 | 269.72 |
| Polynomial | 487.15 | 70.23 | 573.89 |
| Triangular matrix | 235.04 | 68.10 | 423.44 |
| Dependency pairs | 228.55 | 59.31 | 539.78 |
| 2D plans | 51.23 | 20.89 | 127.80 |
| Extended plans | 298.08 | 49.73 | 274.88 |
| Targeted plans | 140.75 | 21.53 | 170.08 |
| Loop checks | 7.14 | 0.43 | 1.29 |
| Combined | 1,535.00 | 314.48 | 2,240.07 |

### New certificates

| TPDB system | Evidence |
|---|---|
| Bouchare_06/05.xml | automaton |
| Bouchare_06/11.xml | automaton |
| Bouchare_06/12.xml | automaton |
| ICFP_2010/142150.xml | matrix |
| Secret_05_SRS/jambox4.xml | automaton |
| Secret_06_SRS/1-matchbox.xml | loop |
| Secret_06_SRS/2-matchbox.xml | automaton |
| Secret_07_SRS/num-519.xml | loop |
| Secret_07_SRS/num-525.xml | loop |
| Secret_07_SRS/num-530.xml | loop |
| Trafo_06/un04.xml | loop |
| Waldmann_07_size12/size-12-alpha-3-num-47.xml | loop |
| Waldmann_07_size12/size-12-alpha-3-num-7.xml | loop |
| Zantema_04/z045.xml | automaton |
| Zantema_04/z064.xml | automaton |

## Single-threaded replay with composition and indexed record fields

The median for Leanzempic was **248.26 ms**. 4 of seven rounds finished
under 250 ms. We used the same checker, 1,658 systems and saved proposals
as the preceding 306.37 ms run. All 92,848 masks matched across runs.
All three implementations matched the independent reference and replayed
all 804 witnesses individually. The other 854 systems remain undecided.

The Apple M3 ran Lean 4.36.0 and GHC 9.14.1 with `-O2`. Each engine
ran on one thread. After a warmup, the harness rotated engine order
over seven rounds. Each total sums per-system checking time across all
eight workloads. The combined row is the median of those totals.
Search, parsing and startup are excluded. Lazy index construction during
checking is included. The prior column is historical and can reflect
differences in machine load.

| Median (ms) | Native Lean | Leanzempic | Handwritten Haskell | Prior Leanzempic |
|---|---:|---:|---:|---:|
| Additive | 84.62 | 24.33 | 210.43 | 25.03 |
| Polynomial | 472.47 | 51.19 | 485.55 | 69.78 |
| Triangular matrix | 188.15 | 52.10 | 388.37 | 52.99 |
| Dependency pairs | 186.30 | 47.97 | 351.92 | 50.95 |
| 2D plans | 43.33 | 19.37 | 89.07 | 19.16 |
| Extended plans | 274.73 | 43.09 | 243.14 | 49.82 |
| Targeted plans | 111.61 | 16.70 | 118.09 | 37.98 |
| Loop checks | 6.07 | 0.29 | 0.84 | 0.29 |
| Combined | 1,346.43 | 248.26 | 1,819.98 | 306.37 |

| Engine | Minimum round (ms) | Maximum round (ms) |
|---|---:|---:|
| Native Lean | 1,298.07 | 2,748.34 |
| Leanzempic | 239.20 | 407.14 |
| Handwritten Haskell | 1,714.75 | 3,333.10 |

The compiler composes affine and triangular transformations in a strict
forward loop. It inlines packed sums for dependency pairs and checks
operand bounds once for eligible large arithmetic blocks in the plan
workloads. Targeted plans benefit from lazy indexes on record fields.
The [kernel tests](../../tests/WordKernels.lean) and [independent Haskell
checks](../../tests/WordKernelsMain.hs) exercise noncommuting inputs,
large operands, overflow followed by an out-of-range key, and lookups
on both sides of the 4,096-entry cache limit.

## Serial replay with cached membership and linear reversal

On Apple M3, Lean 4.36.0 and GHC 9.14.1 with `-O2`, Leanzempic took
**306.37 ms** at the median. All three implementations ran serially.
We replayed the same candidates as commit `6c4c1dd`. All 92,848 masks
(1,658 systems × eight workloads × seven rounds) matched that run.
Each round sums checking time, excluding discovery, parsing and startup.
Engine order rotates after a warmup. The combined row reports the median
of the round totals. Individual rows have their own medians.

| Median (ms) | Native Lean | Leanzempic | Handwritten Haskell |
|---|---:|---:|---:|
| Additive | 81.57 | 25.03 | 172.48 |
| Polynomial | 423.62 | 69.78 | 440.66 |
| Triangular matrix | 186.96 | 52.99 | 347.67 |
| Dependency pairs | 186.06 | 50.95 | 358.70 |
| 2D plans | 42.71 | 19.16 | 88.86 |
| Extended plans | 258.47 | 49.82 | 230.66 |
| Targeted plans | 110.78 | 37.98 | 97.86 |
| Loop checks | 5.97 | 0.29 | 0.77 |
| Combined | 1,298.78 | 306.37 | 1,742.49 |

| Engine | Minimum round (ms) | Maximum round (ms) |
|---|---:|---:|
| Native Lean | 1,283.50 | 1,324.14 |
| Leanzempic | 303.35 | 319.21 |
| Handwritten Haskell | 1,715.46 | 1,788.10 |

The checker and candidate search are unchanged. The compiler checks the
definitions of both reverse and append before replacing repeated singleton
appends with a linear accumulator. With packed tables enabled, it also
recognizes membership scans over the first key of each row. A lazy bit mask
covers keys 0 through 63 on 64-bit targets. Other queries use the original
scan. The first lookup pays for building the mask. For a final call whose
first argument being zero guarantees a zero result, the emitter can skip
computing a safe scalar second argument.

### Paired comparison with `6c4c1dd`

In a separate paired run, the previous compiler took **421.55 ms** and the
updated one took **368.69 ms** at the median (12.5% less time).
The new build won all seven measured rounds. We alternated the order
for each workload and round after a warmup, checking every mask against
the reference. Both builds used the same serial driver and GHC flags.
To reproduce, save the earlier generated module before rebuilding and run
`python3 -B bench/termination/compare_tables.py --baseline previous/FullCheck.hs`
after the full replay. Results go to `build/termination/full/compiler_comparison.csv`.

| Workload (ms) | Previous | Updated |
|---|---:|---:|
| additive | 26.91 | 26.73 |
| polynomial | 71.98 | 80.30 |
| matrix | 60.16 | 63.83 |
| dp | 96.19 | 61.20 |
| plan | 26.31 | 22.42 |
| extended | 57.21 | 54.83 |
| target | 65.86 | 44.53 |
| loop | 0.31 | 0.31 |
| Combined | 421.55 | 368.69 |

## Previous single-threaded replay with packed tables

The generated Haskell took **621.93 ms** at the median on Apple M3.
The checker logic and candidate files are unchanged from `2410431`.
The Lean file enables `zempic.packTables` only at extraction. No engine
used parallel batches. Previous serial medians of 547.14 and 479.87 ms
are historical measurements, so differences include machine variability.

[The compiler](../../Zempic/Emit.lean) packs small table columns lazily
and reuses a pure table predicate. On eligible folds it specializes up to
three zero-column cases. An accumulator can be treated as zero only if
it starts at zero and the recurrence preserves that property under the
guard. The compiler iteratively removes assumptions that fail this test.
A large key, an unsupported table or arithmetic overflow uses exact arithmetic.
The costs of creating and using these caches on first demand are included.

### Median checking times in milliseconds

| Workload | Native Lean | Leanzempic | Handwritten Haskell |
|---|---:|---:|---:|
| Additive | 123.94 | 36.57 | 247.28 |
| Polynomial | 631.05 | 84.36 | 573.54 |
| Triangular matrix | 282.96 | 70.92 | 454.75 |
| Dependency pairs | 293.24 | 123.03 | 513.53 |
| 2D plans | 66.89 | 53.50 | 106.89 |
| Extended plans | 398.38 | 110.26 | 308.63 |
| Targeted plans | 178.55 | 78.36 | 129.52 |
| Loop checks | 9.20 | 0.45 | 1.51 |
| Combined | 2,067.54 | 621.93 | 2,452.35 |

| Engine | Minimum round (ms) | Maximum round (ms) |
|---|---:|---:|
| Native Lean | 1,736.44 | 3,240.66 |
| Leanzempic | 412.13 | 1,006.14 |
| Handwritten Haskell | 2,092.68 | 3,459.60 |

Lean 4.36.0 and GHC 9.14.1 with `-O2`. Each measured round sums
per-system checking times across 1,658 problems and eight workloads.
The combined row is the median of seven such totals after one warmup.
Engine order rotates. Discovery, parsing, printing and startup are excluded.

All implementations matched the reference. All 92,848 masks were identical
to the previous run and all 804 witnesses replayed individually on all three
engines. The compiler tests cover short tables, every byte lane, columns
that exceed a byte, keys beyond the cache, large natural numbers, index
fallback and predicates that need entries beyond the packed prefix.

### Paired compiler comparison

The three-engine run showed substantial variation across all engines. To
isolate the compiler change, [compare_tables.py](compare_tables.py) rebuilt
the same source with packing disabled. Its generated Haskell matched the
previous version byte for byte. Each workload ran consecutively on both
binaries, alternating their order by workload and round. All 1,658 masks
per workload matched the reference on both builds.

After one warmup, the packed implementation won all seven round totals.
The median fell **22.7%**, from 521.41 to 402.88 ms. The 2D, extended and
targeted plan medians increased. Neither run reached 250 ms serially.

| Workload (ms) | Packing off | Packing on |
|---|---:|---:|
| Additive | 65.09 | 28.98 |
| Polynomial | 104.41 | 69.11 |
| Triangular matrix | 68.47 | 55.30 |
| Dependency pairs | 129.66 | 87.25 |
| 2D plans | 25.43 | 25.85 |
| Extended plans | 53.65 | 56.89 |
| Targeted plans | 52.54 | 54.75 |
| Loop checks | 0.29 | 0.28 |
| Combined | 521.41 | 402.88 |

## Earlier serial checking and parallel throughput

On Apple M3, the generated Haskell took **547.14 ms serially**
and **196.64 ms in batch mode**. The batch result measures
wall time for many independent calls. A single call still runs sequentially.
The prior serial median of 479.87 ms appears below for historical context.

The checker definitions, candidates and exact arithmetic are unchanged.
All three engines matched every reference mask across all 1,658 systems
and eight workloads. Each serial mask also matched the prior run. All
804 individual witnesses replayed against reimported XML.

### Median times in milliseconds

| Workload | Lean serial | Generated serial | Manual serial | Lean batch | Generated batch | Manual batch |
|---|---:|---:|---:|---:|---:|---:|
| Additive | 89.36 | 65.16 | 191.81 | 67.68 | 20.47 | 53.06 |
| Polynomial | 483.47 | 114.71 | 468.02 | 200.05 | 35.35 | 161.33 |
| Triangular matrix | 212.27 | 78.21 | 366.54 | 107.22 | 25.59 | 124.32 |
| Dependency pairs | 199.27 | 129.90 | 361.03 | 106.82 | 43.16 | 117.11 |
| 2D plans | 44.53 | 25.70 | 99.25 | 45.58 | 13.39 | 28.80 |
| Extended plans | 289.22 | 57.83 | 233.15 | 130.81 | 24.30 | 72.46 |
| Targeted plans | 121.61 | 60.12 | 111.92 | 66.16 | 25.06 | 47.75 |
| Loop checks | 6.87 | 0.38 | 0.86 | 31.06 | 1.11 | 1.27 |
| Combined | 1,482.98 | 547.14 | 1,838.52 | 748.01 | 196.64 | 612.07 |

| Engine | Serial range (ms) | Batch range (ms) |
|---|---:|---:|
| Native Lean | 1,343.48–1,684.63 | 652.20–1,016.46 |
| Leanzempic | 508.49–594.85 | 182.79–241.25 |
| Handwritten Haskell | 1,713.03–2,094.03 | 499.67–693.43 |

### Timing protocol

Both runs use Lean 4.36.0 and GHC 9.14.1 with `-O2`, one warmup, seven
measured rounds and rotating engine order. Each combined result is the
median of the eight-workload round sums. Search, startup, parsing and
printing are excluded. Serial times sum each problem’s checking interval.

[Batch replay](batch.py) parses a workload before starting one wall clock.
It checks ordered chunks of four systems, then waits for all scalar results
before stopping the clock. Native Lean uses `IO.asTask` and
`LEAN_NUM_THREADS=4`. Both Haskell paths use the same chunk scheduler,
`-threaded` and `+RTS -N4 -A32m -qg`. Generated calls use the compiler’s
typed batch functions. Every output is checked against the ordered serial
masks from the independent reference. The batch harness writes
`batch_rounds.csv` and `batch_timings.csv` alongside the serial files.

## Compiler optimization on a fixed checker

The generated implementation took **479.87 ms** at the median,
down from 749.75 ms (36.0% less time). The Lean and handwritten Haskell
sources, inputs and checking protocol are unchanged from commit `5aa0242`.
The first compiler pass measured 501.17 ms. The final version moves the
first two table reads outside scalar summation loops when the table has
at least two entries. Six of seven measured rounds finished below 500 ms.

The [emitter](../../Zempic/Emit.lean) now produces checked word arithmetic,
unboxed recursive results, tail loops for scalar sums and short index lookups.
Each arithmetic optimization has an arbitrary-precision fallback.

All three implementations agreed with the reference. All 92,848 candidate
masks matched the prior run, and all 804 witnesses replayed individually
against freshly imported XML. The checker proofs cover the Lean definitions.
The new compiler paths were tested separately on 1,000 arithmetic cases and
40 short-table cases.

### Checking times in milliseconds

Apple M3, Lean 4.36.0, GHC 9.14.1, exact mode, `-O2`. One warmup preceded
seven rounds with rotating engine order. Each total is the median of round
sums. Search, input parsing and startup are excluded.

| Workload | Native Lean | Leanzempic | Handwritten Haskell |
|---|---:|---:|---:|
| Additive | 81.53 | 56.17 | 158.34 |
| Polynomial | 424.71 | 106.76 | 422.03 |
| Triangular matrix | 189.34 | 67.99 | 333.12 |
| Dependency pairs | 186.72 | 116.31 | 331.25 |
| 2D plans | 42.32 | 24.10 | 85.63 |
| Extended plans | 256.41 | 52.98 | 218.93 |
| Targeted plans | 110.74 | 51.48 | 97.89 |
| Loop checks | 5.99 | 0.27 | 0.75 |
| Combined | 1,294.14 | 479.87 | 1,646.41 |

| Implementation | Fastest round | Slowest round |
|---|---:|---:|
| Native Lean | 1,284.07 | 1,330.33 |
| Leanzempic | 472.69 | 512.90 |
| Handwritten Haskell | 1,644.34 | 1,750.29 |

## Earlier checker optimization

Leanzempic’s median fell from **1,235.96 ms to 749.75 ms**
(39.3% less time). Every candidate mask matched the earlier run across
1,658 systems, eight workloads and seven rounds. Coverage stayed at 804.
All three engines passed 78 labeled cases, including dependency pairs with
weights above 64 bits.

### What changed

* For additive tables, a single natural number replaces the affine form.
  The checker tests the coefficients before choosing this path. Other tables
  still use the general interpreter.
* Dependency pairs reuse the current coefficient and subtract its weight
  from a running suffix total. Each suffix no longer needs a fresh traversal.
  Handwritten Haskell also uses this algorithm with strict accumulators.
* Both dimensions of staged matrix replay now validate and remove rules
  in one pass. Handwritten Haskell already combined these steps.

The Lean source changes benefit both native and generated code. See
`Fast.check_eq`, `reduce_eq` and `Three.reduce_eq` for equivalence proofs.
The compiler and runtime are unchanged. We retained GHC’s default -O2
inlining and unboxing after broader settings showed no consistent benefit.

### Median checking times in milliseconds

One warmup preceded seven rounds with rotating engine order. Each total
is the median of the seven round sums. Discovery, startup and parsing
are excluded. The previous measurements appear below for comparison.

| Workload | Native Lean | Leanzempic | Handwritten Haskell |
|---|---:|---:|---:|
| Additive | 81.90 | 79.81 | 155.46 |
| Polynomial | 418.69 | 173.89 | 419.62 |
| Triangular matrix | 186.73 | 128.85 | 331.47 |
| Dependency pairs | 184.99 | 167.04 | 324.03 |
| 2D plans | 42.03 | 50.86 | 84.20 |
| Extended plans | 254.11 | 96.97 | 214.05 |
| Targeted plans | 109.86 | 53.94 | 95.56 |
| Loop checks | 6.02 | 0.27 | 0.73 |
| Combined | 1,293.22 | 749.75 | 1,622.74 |

## A second parser pass on the remaining single-rule systems

We kept all 799 prior verdicts and added four termination certificates
in Wenzel_16 and one in Zantema_04. Wenzel_16 now has **158 of 226**
certified systems, leaving 68 undecided. Across all families we have
**804 of 1,658 (48.49%)** certified, including 704 termination
proofs and 100 nontermination proofs. The remaining 854 are undecided.

### Reusing earlier certificates

The [second pass](contextual.py) uses affine tables from earlier substitutions
as inputs to another parser. For each proposed table it tries every initial
state and keeps the smallest set of states reachable from one of them.
Every transition from this set stays inside it. Renumbering its states
therefore gives another complete table, which must pass exact replay on
the original rule. No additional proof rule is needed.

| Witness IDs | Family | Product states | States after reduction |
|---|---|---:|---:|
| 1382, 1384 | Wenzel_16 | 66 | 24 |
| 1396, 1397 | Wenzel_16 | 66 | 33 |
| 1559 | Zantema_04 | 44 | 9 |

### Median checking times in milliseconds

Seven measured rounds followed one warmup, with rotating engine order.
Totals are medians of round sums. Timings exclude discovery, parsing and
startup. All three engines agreed with the Python reference on every
candidate mask. All 804 witnesses passed individual replay against
reimported XML. All 74 regression cases passed.

| Workload | Native Lean | Leanzempic | Handwritten Haskell |
|---|---:|---:|---:|
| Additive | 154.26 | 169.40 | 406.12 |
| Polynomial | 418.28 | 172.05 | 418.79 |
| Triangular matrix | 183.31 | 128.13 | 336.20 |
| Dependency pairs | 406.16 | 403.93 | 925.26 |
| 2D plans | 66.73 | 94.43 | 85.23 |
| Extended plans | 501.02 | 184.12 | 216.26 |
| Targeted plans | 180.83 | 74.87 | 98.57 |
| Loop checks | 6.01 | 0.28 | 0.75 |
| Combined | 1,915.83 | 1,235.96 | 2,481.79 |

| Engine | Fastest round (ms) | Slowest round (ms) |
|---|---:|---:|
| Native Lean | 1,908.95 | 1,934.30 |
| Leanzempic | 1,213.51 | 1,256.03 |
| Handwritten Haskell | 2,462.09 | 2,617.22 |

## Earlier context-dependent substitutions for Wenzel_16

Of the 85 Wenzel systems that were previously undecided, 13 now have
termination certificates. **154 of 226** are certified and 72 remain
undecided under these methods. All 786 prior verdicts were retained.
Across all 1,658 systems there are **799 certificates (48.19%)**,
including 699 termination proofs and 100 nontermination proofs.
The remaining 859 systems are undecided.

### How the search works

Previously each input letter always represented the same word. A
[small parser](parser.cpp) can instead choose the word based on its
current state. For example, it can distinguish an a immediately after
a b from another a in a run. Eleven certificates used two parser states
and two used a three-state counter that resets on one letter.

[The table builder](contextual.py) combines the parser state and the
state of an existing affine machine into one index. It composes costs
and multipliers with exact integers, then writes an ordinary U or V
certificate for the original rule. The floating-point parser search
can miss solutions. Its output is untrusted and each table must satisfy
the existing Block.sound conditions. The saved certificates replay
independently of the search.

### Measured checking times in milliseconds

Seven measured rounds after one warmup, rotating engine order.
The total is the median of round sums. Timings exclude discovery,
input parsing and process startup. All three engines agreed with
the Python reference on every result mask. All 799 exported witnesses
passed separate replay against reimported XML. All 72 regression
cases passed.

| Workload | Native Lean | Leanzempic | Handwritten Haskell |
|---|---:|---:|---:|
| Additive | 163.68 | 210.44 | 434.95 |
| Polynomial | 472.32 | 218.04 | 434.07 |
| Triangular matrix | 205.04 | 155.37 | 355.43 |
| Dependency pairs | 447.73 | 455.61 | 1,052.13 |
| 2D plans | 73.22 | 105.79 | 96.09 |
| Extended plans | 550.24 | 253.43 | 222.18 |
| Targeted plans | 194.83 | 92.28 | 100.79 |
| Loop checks | 6.07 | 0.34 | 0.84 |
| Combined | 2,075.69 | 1,461.86 | 2,717.15 |

| Engine | Fastest round (ms) | Slowest round (ms) |
|---|---:|---:|
| Native Lean | 1,920.96 | 2,932.12 |
| Leanzempic | 1,243.43 | 1,963.66 |
| Handwritten Haskell | 2,495.09 | 2,939.29 |

## Previous search on 106 Wenzel_16 systems

We retained all 765 previous verdicts and found 21 additional termination
certificates in Wenzel_16. Family coverage increased from 120 to **141 of 226**.
The remaining 85 Wenzel systems are undecided by these methods. Across all
families we certified **786 of 1,658 (47.41%)**, including 686 termination
proofs and 100 nontermination proofs. There are 872 undecided systems.

### Searching and transferring automata

[The search](affine.cpp) mutates transitions, costs and multipliers together
using simulated annealing in both reading directions. Two fixed seeds explore
machines with 2–12 and 4–15 states. [The substitution step](morph.py) then
tries short words over each successful machine's alphabet as replacements
for individual symbols. Eight systems passed directly and substitutions added 13 more. It composes their affine maps and emits ordinary
`U` or `V` tables for the original rule. The [fast filter](substitute.cpp)
uses floating point and can miss candidates. Python checks the selected
tables using exact integers. Every accepted table still has to pass
the existing Lean checker, its generated Haskell version and the separate
handwritten Haskell checker. No new trusted proof rule is needed.

### Measured checking times in milliseconds

Seven rounds after one warmup, rotating the order of the three engines.
Medians exclude discovery, parsing and startup. The total is the median of
the round sums. The independent reference and all three engines agreed on
every result mask. All 786 exported witnesses passed replay against
reimported XML. All 69 regression cases passed.

| Workload | Native Lean | Leanzempic | Handwritten Haskell |
|---|---:|---:|---:|
| Additive | 208.58 | 197.59 | 536.06 |
| Polynomial | 490.04 | 212.10 | 539.97 |
| Triangular matrix | 209.23 | 167.12 | 389.14 |
| Dependency pairs | 473.88 | 530.41 | 1,241.32 |
| 2D plans | 83.90 | 119.24 | 101.90 |
| Extended plans | 629.30 | 236.57 | 256.66 |
| Targeted plans | 231.52 | 82.54 | 113.89 |
| Loop checks | 7.24 | 0.38 | 1.02 |
| Combined | 2,306.93 | 1,673.37 | 3,133.36 |

| Engine | Fastest round (ms) | Slowest round (ms) |
|---|---:|---:|
| Native Lean | 2,215.22 | 2,707.05 |
| Leanzempic | 1,316.43 | 1,850.48 |
| Handwritten Haskell | 2,667.71 | 4,103.54 |

## Previous Wenzel_16 run with affine automata

We certified **120 of 226** previously undecided Wenzel systems, plus two each in
Trafo_06 and Zantema_04. All 641 earlier verdicts were retained. The full set now has
665 termination proofs, 100 nontermination proofs and 893 undecided systems.
Coverage rose from 38.66% to 46.14%. The HTML report also preserves the earlier
410-system baseline for comparison across all searches.

![Checking times and coverage gains](benchmark.png)

### Why a longer word can score less

In witness `1266`, the rule replaces `aaabaaaa` with `aaaaaaabaaab`.
Read right to left. Start with weight 1. Each complete group of four consecutive
a's multiplies the weight by 14. Each b adds the current weight to the score and
resets the count of a's. The left side scores 14 and the right side scores 2.
Both leave three unmatched a's and weight 14. The same strict decrease holds
for all four possible starting counts, including when a group crosses a boundary.

[The search](block.py) tries patterns from a shortest left side in both
directions. It varies the state after a match and selects a transition to
increase the multiplier. It tries simple letter counts before solving linear
inequalities for nonnegative transition costs. Search failure leaves 106
Wenzel systems undecided.

A `U` (forward) or `V` (reverse) proposal gives the state count, alphabet size
and three row-major tables of destinations, costs and scale increments.
Each edge maps the remaining score x to cost + (1 + increment) × x.
For every rule and starting state, the checker requires equal exit states,
a strictly larger left score and a left multiplier at least as large as the
right one. A suffix therefore cannot cancel the decrease. Positive multipliers
preserve it under any prefix. Lean proves this in `Block.sound`.
The executable translations and parsers are tested separately.

### Median checking times in milliseconds

All engines agreed with the reference across seven measured rounds after
one warmup. We rotated engine order and excluded discovery, parsing and
startup. Each of the 765 witnesses passed individual replay against reimported
XML on all three engines. All 67 regression cases passed.

| Workload | Native Lean | Leanzempic | Handwritten Haskell |
|---|---:|---:|---:|
| Additive | 164.66 | 168.81 | 436.47 |
| Polynomial | 448.05 | 176.52 | 452.24 |
| Triangular matrix | 189.62 | 131.19 | 377.85 |
| Dependency pairs | 415.24 | 411.13 | 1,002.36 |
| 2D plans | 67.61 | 99.34 | 85.66 |
| Extended plans | 501.49 | 192.45 | 220.54 |
| Targeted plans | 184.67 | 74.54 | 100.07 |
| Loop checks | 6.15 | 0.29 | 0.76 |
| Combined | 1,950.84 | 1,329.44 | 2,632.65 |

Combined totals are medians of round sums. Individual rounds ranged from
1,925 to 2,579 ms for native Lean, 1,229 to 1,494 ms for generated Haskell
and 2,481 to 3,717 ms for handwritten Haskell. These numbers describe the
eight workloads together. The targeted plans include other certificate
types alongside affine automata.

## Previous Wenzel_16 and Yolcu_21 run

**641 of 1,658 systems certified (38.66%).** We retained all 640 previous
verdicts and certified termination for Yolcu_21/farkas.xml. That gives
541 termination proofs, 100 nontermination proofs and 1,017 undecided
systems. All three engines matched the Python reference on every candidate
mask and separately replayed every exported witness. All 59 regression
cases passed. The report's original comparison baseline remains 410.

| Family | Previously certified | Now | Undecided |
|---|---:|---:|---:|
| Wenzel_16 | 0 | 0 | 226 |
| Yolcu_21 | 0 | 1 | 8 |

The Wenzel search tracked the longest suffix occurring on either side of
a rule, trying both reading directions. The bounded constraint search found
no valid scoring function. This leaves the termination question open for
these methods.

### How the Farkas certificate works

The first stage adapts [Yolcu's relative proof](https://github.com/emreyolcu/rewriting-collatz/blob/main/proofs/farkas.log).
[arctic.py](arctic.py) reorders its letter matrices for the XML alphabet.
A `J` stage reverses the rules and uses five max-plus coordinates plus a
constant coordinate. Each symbol has 30 row-major entries. Zero encodes
minus infinity and a positive entry encodes its predecessor.

The Lean proof in `Arctic.liftStage` sums the first coordinate of every
suffix starting at marker 0. All rules must weakly decrease every
coordinate. For five rules with a single leading marker on each side,
the marked suffix must decrease strictly in every right context. Earlier
markers cannot gain score. The nine remaining rules contain no marker.
For these, the second stage maps letters a and b to x + 1, letters e, f
and g to 3x + 3, and c and d to the identity. This strictly decreases
each remaining rule. Replay witness `1497` in `plan` mode to check both
stages. The marker proof alone does not certify the full system.

### Median checking times in milliseconds

Apple M3, Lean 4.36.0, GHC 9.14.1. Seven measured rounds after one
warmup, with rotating engine order. The combined time is the median
of round sums. Discovery, parsing, process startup and Python validation
are excluded.

| Workload | Native Lean | Leanzempic | Handwritten Haskell |
|---|---:|---:|---:|
| Additive | 154.76 | 172.31 | 409.31 |
| Polynomial | 424.75 | 170.02 | 423.00 |
| Triangular matrix | 187.26 | 130.78 | 337.72 |
| Dependency pairs | 411.53 | 417.03 | 929.12 |
| 2D plans | 67.15 | 95.28 | 85.14 |
| Extended plans | 505.23 | 192.96 | 217.95 |
| Targeted plans | 184.63 | 73.36 | 92.97 |
| Loop checks | 6.12 | 0.28 | 0.77 |
| Combined | 1,967.43 | 1,242.21 | 2,524.64 |

## Previous nine-family search

The baseline certified termination on 410 systems. The new search retained
every one and found 130 further termination proofs and 100 nontermination
proofs. Of 1,658 total systems, **540 terminate, 100 admit infinite rewriting
and 1,018 remain undecided** under these methods. A failed search has no
implication for termination.

### Previously uncovered families

| Family | Systems | Terminating | Nonterminating | Undecided |
|---|---:|---:|---:|---:|
| Gebhardt_06 | 20 | 1 | 7 | 12 |
| Secret_05_SRS | 16 | 1 | 0 | 15 |
| Secret_06_SRS | 39 | 2 | 0 | 37 |
| Waldmann_06_SRS | 19 | 4 | 4 | 11 |
| Waldmann_07_size11 | 25 | 0 | 3 | 22 |
| Waldmann_07_size12 | 346 | 1 | 71 | 274 |
| Waldmann_23 | 7 | 0 | 1 | 6 |
| Wenzel_16 | 226 | 0 | 0 | 226 |
| Yolcu_21 | 9 | 0 | 0 | 9 |
| Total | 707 | 9 | 86 | 612 |

Seven of the nine families have at least one conclusive answer. The largest
gain was in Waldmann_07_size12 with 72 decisions. Of the 135 new decisions
elsewhere, 75 are from additional 3D matrix search on ICFP_2010. Overall
the finite-state scorer added 55 proofs, including all nine positive results
in the targeted families. These counts assign only one proof source per
system. The two search directions have disjoint successes.

### All three implementations

Local macOS arm64 run with Lean 4.36.0 and GHC 9.14.1. Median milliseconds
over seven measured rounds after one warmup, rotating engine order. Totals
are medians of round sums. All engines matched the independent reference
on every mask and verdict. All 52 regression cases passed. The offline
report includes 100 interactive traces covering 1,663 rewrite steps.

| Workload | Native Lean | Leanzempic | Handwritten Haskell |
|---|---:|---:|---:|
| Additive | 153.70 | 169.51 | 414.26 |
| Polynomial | 432.54 | 171.57 | 420.57 |
| Triangular matrix | 183.89 | 127.61 | 332.81 |
| Dependency pairs | 411.44 | 402.21 | 934.10 |
| 2D plans | 67.74 | 94.38 | 85.89 |
| Extended plans | 507.83 | 187.54 | 215.12 |
| New termination proposals | 168.55 | 57.84 | 92.56 |
| Loop checks | 6.08 | 0.29 | 0.75 |
| Combined | 1937.42 | 1206.27 | 2509.15 |

Combined times ranged from 1,892.77 to 2,150.26 ms for native Lean,
1,189.48 to 1,353.46 ms for Leanzempic, and 2,468.25 to 2,597.48 ms for
handwritten Haskell. The dependency-pair ranges overlap for native and
generated code. The loop entries are short relative to clock granularity.
Timing includes checking and result construction. It excludes input parsing,
discovery, program startup and the separate Python reference. The results
are specific to the implementations in this snapshot.

Each of the 640 exported witnesses was also replayed individually on all
three engines after reimporting its XML rules. To inspect a nontermination
result, use file ID 1262 and method `loop` for Waldmann_23/4.xml.

### What is verified

[Finite-state scoring](automata.py) remembers preceding symbols. It uses
Z3 to assign nonnegative integer costs after rational scaling. For a state
q, letter a and suffix w, the score is the cost of reading a plus a positive
integer multiplier times the score of w in the next state. Each certificate
contains an upper bound on the advantage one state can have over another
on any common suffix. Local transition inequalities prove that bound by
induction. The checker requires strict decrease in every starting state with
enough slack to cover the suffix and no reduction of the left multiplier
below the right multiplier. Thus the decrease survives arbitrary left and
right contexts. The first heuristic experiment understated a suffix cost.
Those preliminary candidates were discarded. Only exact checks count.

A score plan uses S for forward rules and T for reversed rules. Both require
the number of states, alphabet size, multiplier and three comma-separated
tables in row-major order (next states, costs, and continuation bounds).
The proof of `Scoring.sound` uses propext and Quot.sound. The new cases of
`Removal.sound` also check the optional reversal.

[Forward closure search](loops.cpp) and [priority search](priority.cpp)
extend a partial derivation by matching a rule, including overlaps that
require additional context. [Binary graph search](cycles.cpp) also checks
for cycles in the graph of 25-letter words on selected length-preserving
binary systems. The generator is untrusted. The separate `loop` mode in
each implementation requires a nonempty sequence, membership of each rule,
identical surrounding context on both sides of each step, and a final word
containing the initial word as a contiguous factor. This suffices because
the same sequence can run again in the surrounding context. Lean proves
`Loops.sound` from propext, Classical.choice and Quot.sound. Of the 100
traces, 12 close exactly and 88 return to a larger word. The longest is a
144-step cycle on Waldmann_23/4.xml.

Each trace encodes the initial word, the final left and right contexts and
one or more steps separated by semicolons. The four fields of a step are
the prefix, left side, right side and suffix, separated by slashes.
In loop mode an output of 1 certifies **nontermination**. A zero rejects
the proposed witness. The dash marks a missing loop, rejected immediately.
In the other modes a successful candidate certifies **termination**.

### Reading the results

The two added workloads include one new termination attempt per input
(a rejecting zero score where there was no proposal) and a separate loop
check per input (100 submitted traces and 1,558 missing entries).
These are aggregate checker times, not per-proof latency. Do not infer
speed of discovery from the checking comparison. For example, the two
new matrix passes took roughly 12 and 288 seconds, and scoring synthesis
took roughly 50 seconds before additional searches. These are separate
measurements, not an end-to-end sum.

The original six methods use the same recorded candidates as the
410-system benchmark. The inputs are from the pinned competition archive.
This is a local experiment, not an official competition result.

## Previous extended benchmark results

Coverage rose from 114 to **410 of 1,658 systems** (6.88% to 24.73%).
All 114 prior proofs remain covered. The remaining 1,248 cases are undecided.
The 296 new proofs include 258 on ICFP_2010, 22 on Zantema_04, eight on
Waldmann_19 and eight across three other families. Nine families still
have no accepted certificates, including Waldmann_07_size12 and Wenzel_16.

Median milliseconds on macOS arm64 with Lean 4.36.0 and GHC 9.14.1.
The combined row is the median of seven round totals after one warmup.

| Workload | Native Lean | Leanzempic | Handwritten Haskell | Systems certified |
|---|---:|---:|---:|---:|
| Additive | 153.52 | 167.59 | 405.73 | 2 |
| Polynomial | 414.98 | 168.65 | 420.15 | 18 |
| Triangular matrix | 184.27 | 126.65 | 334.53 | 7 |
| Dependency pairs | 408.20 | 412.04 | 928.12 | 11 |
| Prior plans | 67.92 | 95.19 | 85.34 | 113 |
| Extended plans | 498.75 | 186.66 | 215.51 | 410 |
| Combined | 1730.77 | 1164.33 | 2406.33 | 410 distinct |

The combined ranges were 1718.58–1786.53 ms for native Lean,
1136.80–1187.25 ms for Leanzempic and 2365.68–2432.55 ms for handwritten
Haskell. The dependency-pair ranges for Lean and Leanzempic overlap.
Every mask and verdict matched the reference. All three engines replayed
one exported certificate per success against freshly imported XML.
All 37 regression fixtures passed.

### Where the gains came from

| Selected proof source | New systems |
|---|---:|
| 3D tuning including deeper search | 215 |
| 3D staged rule removal | 20 |
| Graph-guided dependency pairs | 27 |
| Solver-guided linear stages | 21 |
| 2D tuning | 13 |

These are the sources selected by this search order. Some proofs combine
multiple stages. The numbers do not measure the marginal contribution of
a technique when every other technique is held fixed.

### Search costs

The run used saved candidates. Separately recorded proposal phases were
20.27 s for earlier 2D plans, 23.29 s for 3D stages, 187.73 s for guided
search including validation, 4.52 s for 2D tuning, 68.62 s for 3D tuning
and 83.70 s for deeper search. These sum to about 388 seconds. The phases
ran separately with varying machine load and some overlap. This is an
estimate of search cost, not a measured end-to-end elapsed time.
The engine timings exclude that shared discovery work.

## Previous five-method results

The three engines agreed on all candidate masks and plan verdicts across
1,658 problems. We exported a certificate for each of 114 distinct systems
(6.88%, up from 21 or 1.27%) and replayed each on all three engines against
freshly imported XML. The remaining 1,544 are undecided. Of 113 successful
plans, 86 used multiple stages and 82 included reversal. The longest used 22
stages on ICFP_2010/27023.xml. The polynomial method also covered
ICFP_2010/247504.xml, which the plan search missed.

Median checking times in milliseconds on macOS arm64, seven rounds after warmup.

| Method | Native Lean | Leanzempic | Handwritten Haskell | Systems certified | Newly covered |
|---|---:|---:|---:|---:|---:|
| Additive | 153.40 | 169.40 | 410.03 | 2 | 2 |
| Polynomial | 418.23 | 171.72 | 422.20 | 18 | 16 |
| Triangular matrix | 184.30 | 125.49 | 329.78 | 7 | 2 |
| Dependency pairs | 410.33 | 404.02 | 936.75 | 11 | 1 |
| Multi-stage replay | 67.50 | 94.60 | 86.52 | 113 | 93 |
| Combined | 1234.42 | 957.68 | 2208.07 | 114 distinct | 114 |

Totals ranged from 1223.80–1255.10 ms for Lean, 951.06–980.80 ms for
generated Haskell and 2159.28–2234.66 ms for handwritten Haskell.
The new replay accounts for one plan per problem in addition to 1,697,792
original candidate checks. Native Lean won replay. Generated Haskell won
the combined workload. The handwritten implementation filters and checks
in one traversal while Lean and generated Haskell perform separate passes.

**Shared proposal search took 20.270 seconds**, measured once and excluded
from these timings. That cost dominates obtaining new proofs. The comparison
does not measure end-to-end solver speed. The 28 hand-labeled regression cases
include incomplete, reversed and invalid plans.

## Reproduce

Use Lean 4.36.0, GHC 9.14.1, a C++17 compiler and Python 3.10 or newer.
Install the Python bindings for Z3 (z3-solver) for synthesis and the tests.
This run used Z3 5.5.0 and Python 3.15.2. The archived [TermCOMP database](https://github.com/TermCOMP/TPDB/tree/bf19a3c906ac76a49251779e41c3adf144caa16c/SRS_Standard)
is pinned to the same revision as the original three-symbol test. From
the repository root, skip the git commands if that checkout already exists.

```sh
sh bench/termination/full-build.sh
python3 -B bench/termination/full_tests.py
git clone --filter=blob:none --sparse https://github.com/TermCOMP/TPDB.git build/TPDB
git -C build/TPDB checkout bf19a3c906ac76a49251779e41c3adf144caa16c
git -C build/TPDB sparse-checkout set SRS_Standard
cp bench/termination/recorded/*.txt build/termination/full/
python3 -B bench/termination/full.py --replay
python3 -B bench/termination/witnesses.py
python3 -B bench/termination/summarize.py
python3 -B bench/termination/report.py
# Optional paired compiler comparison (writes table_comparison.csv)
python3 -B bench/termination/compare_tables.py
# Optional separate throughput run
python3 -B bench/termination/batch.py
# Optional README graphic (requires rsvg-convert)
python3 -B bench/termination/chart.py
```

The recorded proposals are aligned by sorted XML path, one line per system.
The reference and all three engines check them again. To search from scratch
instead, omit the copy step and remove `--replay`.
Regenerating can change the proposals across solver versions and platforms.
The last four steps write results and replayable certificates under
`build/termination/full/`. In `results.csv`, bit k of the hexadecimal mask
means candidate k (zero-based) passed. For the loop workload a set bit indicates nontermination. The witness index lists the first
successful method in benchmark order, its first passing coefficient table,
and all successful methods. To replay any entry, set id and method according
to `witnesses/index.csv` and run the following commands.

```sh
dir=build/termination/full
file=$dir/witnesses/$id
.lake/build/bin/fullcheck "$file.rules" "$file.coeff" "$method"
"$dir/check" generated "$file.rules" "$file.coeff" "$method"
"$dir/check" manual "$file.rules" "$file.coeff" "$method"
```

A successful single certificate prints 1 followed by checking time in nanoseconds.
Each rules line contains space-separated rules with a greater-than sign
between comma-separated words of natural symbol IDs. The empty word has no
digits. The XML importer numbers symbols in sorted order per system, retains
rule order and verifies matching variable tails. It supports unary string
systems under full rewriting. Each candidate line contains a space-separated
table indexed by ID. Unlisted entries default to the identity with zero mark.
Use trusted inputs. These research drivers impose no resource limits.

## What is proved

Every table entry has six natural numbers `a,b,u,v,m,d`. A symbol acts on
natural pairs by `((a+1)x + by + u, y + v)`. The word ab means applying b
first and then a. For direct proofs the first coordinate must drop strictly
and the second must never increase. Coefficient comparison proves this for
all suffix values. The first diagonal entry is positive, so prefixing a
word preserves strict decrease.

- **Additive** uses translations in the first coordinate.
- **Polynomial** uses degree-one natural polynomials with positive slope.
- **Matrix** uses affine upper-triangular 2×2 matrices with second diagonal
  fixed at one. For example, a shear and a translation can distinguish ab
  from ba even though the symbol counts match.
- **Dependency pairs** require weak decrease of ordinary rules. For every
  right-side suffix whose head also heads a left side, the marked left side
  must strictly dominate that marked suffix. The marked head maps its tail
  to `mx + d`. The proof uses induction on that rank and accessibility of
  the tail. This processor orients every pair at once, without graph splitting.

Lean's `full_sound` derives well-foundedness of rewriting from checker
acceptance for any table and any finite system. Its dependencies are
`propext`, `Classical.choice` and `Quot.sound`. XML conversion, the enumeration
driver, generated executable and compiler toolchain remain outside the proof.
The checker does not consume general CeTA certificates or prove nontermination.

## Multi-stage matrix certificates

The fifth method, `plan`, tries a different sequence of tables for each
problem. A stage begins with F to keep the current direction or R to reverse
every word, including words already reversed by earlier stages. Stages are
separated by semicolons. Here the six coefficients encode the more general
map `((a+1)x + by + u, mx + dy + v)`. Column vectors are used throughout.
The second row may now mix both coordinates or reset them.

1. Check all six coefficients of each left composite dominate their right
   counterparts. This guarantees weak decrease in both coordinates.
2. Remove the rules with strictly decreasing first constant. A strictly
   positive first diagonal preserves that drop under every prefix.
3. Continue on the remaining rules. Accept only if no rules remain.

The Lean proof `Removal.sound` combines induction on the first coordinate
with accessibility under the residual rewrite relation. Reversing all words
transports each step to a reversed step. The proof uses `propext` and
`Quot.sound`. The checker does not rely on the generator's success flag.

[The C++ proposal search](plan.cpp) tries small matrices in both directions,
restarting after each successful removal. The search caps attempts per stage
at 90,000 for up to three symbols and 8,000 otherwise. It skips potentially
overflowing products. A failed search may miss a proof. Exact checkers
independently inspect each proposal, including incomplete plans with a final
length check. [The Python reference](plans.py) uses 3×3 homogeneous matrices
and unbounded integer arithmetic. All engines get identical plans.

### Example from Bouchare_06/02.xml

With zero-based symbol names, the input rules are `010 → 10`, `111 → 101`
and `00 → 111`. The first table maps 0 to `(x+y,y+1)` and 1 to `(x,0)`.
This removes `00 → 111` despite its increase in length. Counting ones now
removes `111 → 101`. Counting zeros removes the last rule. To replay this
example, set `id=0001` and `method=plan` in the instructions above.

## Extended certificates and search

The sixth workload replays one proposal per system. It includes all prior
successes in this run. The original five workloads still run separately.
Each line in `extended.txt` corresponds to the same line of `systems.txt`.
The `extended` column in the data uses the same executable mode as `plan`.
Use bit zero for either plan workload. The witness index prefers the first
successful method and records the executable mode in its method column. The additional target and loop methods use bit zero. Each index row with method loop certifies nontermination.

### Higher-dimensional matrices

C keeps the current orientation. B reverses it. Each token holds a 3×4
affine matrix in row-major order, with the first diagonal entry stored minus
one. The final column is the translation. All coefficients are natural.
As in two dimensions, a stage requires componentwise weak decrease and
removes rules with strictly decreasing first constant. Lean's
`Three.liftStage` proves this reduction. The Python reference uses homogeneous
4×4 matrices. The Haskell reference composes rows from the left.

[Randomized 3D search](cube.cpp) proposes stages that eliminate one or more
rules. Two further searches adjust entries of [2D](tune2.cpp) and
[3D](tune.cpp) multiplicative matrices by simulated annealing. They fit
inequalities on rule products, rewarding a strict first diagonal drop.
Translation by the first unit vector converts a multiplicative matrix M to
the affine map Mx + Me₁ − e₁. Its translation is nonnegative because
M₁₁ ≥ 1. A final search spends more trials on unsolved multi-rule inputs.
Scores are heuristic. The independent reference and all three checkers
require exact natural arithmetic for acceptance.

### Solver-guided search and dependency graphs

[The Z3 search](guided.py) fixes polynomial slopes and solves linear rational
inequalities for nonnegative translations. At least one rule must decrease
strictly. Clearing denominators produces integer coefficients. The procedure
can continue on residual rules after earlier matrix stages.

The dependency graph uses defined symbol heads as vertices. For each rule,
edges lead to every defined head in its right side. Mutual reachability
identifies strongly connected components. The solver shares a weak additive
measure across components and imposes strict marked offsets inside each
component. A reverse traversal of the acyclic component graph lifts offsets
enough to orient edges between components. G checks that final dependency
table and H does so after reversal. Either must end a plan. All edges are
rechecked, so the proof need not trust the graph algorithm, solver or search.
This is a head-based approximation of dependencies.

Of the 28 selected graph certificates, 26 had one component. Two had two
components connected by an edge. This count describes the successful proof
structure. It does not establish that no other method could solve them.

## Experimental design

Each of the four original methods receives 256 deterministic coefficient tables shared across
systems. The additive family covers all pairs of weights 1 through 16 on the
first two IDs. Other entries and methods use bounded, seeded choices detailed
in `candidates`. These are samples, with possible duplicate effective
interpretations. Search does not stop after success. This differs from the
earlier 4,096-triple experiment, so the two speeds are not directly comparable.

The independent Python oracle composes transformations left to right and
uses a set of defined symbols. The compiled checkers recurse from the right
and scan rule heads. The two Haskell modes share strict input types, while
the handwritten mode supplies its own traversal, arithmetic and search.
Both use GHC -O2. Leanzempic uses exact natural arithmetic.

Every timing includes table traversal, checking, and assembling the acceptance
mask. Candidate generation, XML conversion, process startup, input parsing,
printing and the Python oracle are excluded. All candidates are already in
memory. Each round launches fresh processes, rotates engine order and sums
per-system times. For the fifth method we time replay of one plan per system.
Proposal generation is measured separately from replay. The total is the median of the round totals. We discard
one warmup and retain seven rounds. This measures bounded certificate search
on real competition inputs, not end-to-end competition solver performance.

## Previous four-method results

macOS arm64, Lean 4.36.0, GHC 9.14.1, median milliseconds. All three
implementations agreed with the independent oracle on every candidate bit.

| Family | Native Lean | Leanzempic | Handwritten Haskell | Systems certified | Newly covered in row order |
|---|---:|---:|---:|---:|---:|
| Additive | 154.16 | 166.28 | 404.29 | 2 | 2 |
| Polynomial | 423.27 | 169.23 | 418.35 | 18 | 16 |
| Matrix | 185.24 | 131.46 | 334.28 | 7 | 2 |
| Dependency pairs | 408.00 | 395.89 | 935.06 | 11 | 1 |
| Combined | 1165.39 | 866.24 | 2100.91 | 21 distinct | 21 |

Across the seven measured rounds, total times ranged from 1155.07 to 1179.68 ms
for Lean, 854.56 to 880.04 ms for generated Haskell and 2070.03 to 2148.07 ms
for manual Haskell. The dependency pair ranges overlap for Lean and generated
Haskell. The largest advantage came from polynomial interpretation.

All 1,658 systems were included. Each engine tried 1,697,792 assignments per
round. No certificate was found for 1,637 systems. We replayed one witness
per certified system individually in all three engines. Among the sampled
tables, only matrices certified ICFP_2010/264370 and 264405, and only dependency
pairs certified ICFP_2010/249386. To replay that last example, set
`id=0329` and `method=dp` in the commands above.
