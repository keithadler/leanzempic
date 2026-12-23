# Verified SAT decisions on the full 2002 industrial track

[Lean CDCL](Cdcl.lean) · [Soundness proof](Sound.lean) · [Handwritten Haskell](Manual.hs) · [Full results](full.csv) · [Earlier DPLL sample](DPLL.md)

All 183 formulas from the [SAT Competition 2002 industrial archive](https://zenodo.org/records/11579848)
were submitted to each of six solvers. This comparison covers that track only.

[Separate Tenet-SAT comparison](LRAT.md) measures checking existing UNSAT proofs.

## Results

![Solved before and after the search changes](coverage.svg)

| Engine | SAT | UNSAT | Solved | Timeout | Unknown | Error | Shared median (ms) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lean | 37 | 83 | 120 | 63 | 0 | 0 | 38.92 |
| Leanzempic | 47 | 88 | 135 | 48 | 0 | 0 | 33.52 |
| Haskell | 42 | 79 | 121 | 62 | 0 | 0 | 39.90 |
| MiniSat | 56 | 62 | 118 | 65 | 0 | 0 | 11.00 |
| CaDiCaL | 56 | 76 | 132 | 51 | 0 | 0 | 21.48 |
| Kissat | 56 | 86 | 142 | 41 | 0 | 0 | 19.22 |

The shared median covers the 76 inputs that all six engines solved.
Leanzempic solved 12 instances where all three external solvers timed out.
At least one external solver solved 25 instances where Leanzempic timed out.
All overlapping verdicts agreed.

| Engine | Before | Now | Gained | Lost |
|---|---:|---:|---:|---:|
| Lean | 119 | 120 | 1 | 0 |
| Leanzempic | 128 | 135 | 7 | 0 |
| Haskell | 120 | 121 | 1 | 0 |
| MiniSat | 121 | 118 | 0 | 3 |

The [previous full run](counting.csv) launched four solvers per input.
CaDiCaL and Kissat are new to this run. Contention changed, so differences
between runs reflect both implementation changes and measurement conditions.

Each input ran once per solver, after two warmup calls per executable.
Six processes launched together, rotating the start order per input.
The one-second subprocess deadline includes startup, DIMACS reading,
parsing, solving, any internal validation and exit. Download and normalization
are excluded. Timeouts have no verdict and do not enter the shared median.
CaDiCaL and Kissat run with `-q -n` to suppress diagnostics and model output.
They run independently and do not supply hints or results to the other solvers.

## Solve counts by family

The verified counting rule accounts for a distinctive result. The Lean-based
search and handwritten port decided all 15 `homer` inputs. Twelve of those
timed out for all three external solvers. On the `dp` family, CaDiCaL solved
19 of 22 and Leanzempic solved 10. Readers can regenerate this table from
the raw measurements with [families.py](families.py). Grouping uses filenames
only after the run.

| Family | Inputs | Lean | Leanzempic | Haskell | MiniSat | CaDiCaL | Kissat |
|---|---:|---:|---:|---:|---:|---:|---:|
| `bart` | 21 | 21 | 21 | 21 | 21 | 21 | 21 |
| `bmc` | 10 | 7 | 7 | 6 | 8 | 8 | 8 |
| `ca` | 8 | 6 | 6 | 5 | 8 | 8 | 8 |
| `cache` | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `comb` | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `dp` | 22 | 10 | 10 | 8 | 18 | 19 | 18 |
| `f2clk` | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `fifo` | 4 | 0 | 0 | 0 | 1 | 1 | 0 |
| `fpga_routing` | 32 | 11 | 25 | 15 | 30 | 29 | 30 |
| `homer` | 15 | 15 | 15 | 15 | 0 | 0 | 3 |
| `ip` | 4 | 0 | 0 | 0 | 2 | 1 | 1 |
| `med` | 4 | 2 | 3 | 3 | 3 | 4 | 4 |
| `rand_net` | 48 | 48 | 48 | 48 | 25 | 40 | 48 |
| `w` | 7 | 0 | 0 | 0 | 2 | 1 | 1 |

## Implementation changes

The Lean search marks variables on the implication trail instead of constructing
every intermediate resolvent. It still records resolution steps. Proof replay
keeps the table in a state record so generated recursive calls can reuse
the growing array. Activity updates merge a sorted list of bumped variables
with the existing ranking. The handwritten port retains its own conflict
analysis and replay code.

Both Haskell drivers parse canonical DIMACS using strict ByteStrings and run
with GHC defaults adjusted by `-A16m -O256m`. Generated Haskell uses checked
machine words with an exact Natural retry on arithmetic overflow. The
[exact replay script](check_exact.py) separately checks completed answers
outside the timed comparison. It confirmed all 135 Leanzempic decisions.

## Verified counting

Each clause of more than two literals requires a true occurrence. Group
occurrences greedily, placing two in the same group only when the input
proves they cannot both be true. For example, the binary clause
`¬x ∨ ¬y` permits grouping `x` with `y`. If the groups are fewer than
the clauses demanding a true occurrence, no assignment satisfies the input.

[The proof](Sound.lean) shows that each satisfied demand increases the
number of occupied groups. It counts occurrences even when a literal
appears repeatedly. The check limits grouping to 1,024 occurrences to
control the cost of pairwise comparisons. Larger or inconclusive cases
continue to CDCL. Solver code receives only the variable count and clauses.
The regression suite includes 23 shuffled, signed pigeonhole cases and
a direct check that repeated clauses cannot force a false contradiction.

## Verified circuit preprocessing

Before CDCL, all three implementations try structural hashing on formulas
with no unit or empty clauses and exactly one clause longer than three
literals. The check uses the formula alone. It recognizes a signed AND gate
from one ternary clause and two binary clauses. Gates with matching inputs
in either order have equivalent outputs. Hash collisions alone never merge
two gates. The checker uses pairs of clauses to show that setting an output
selector to true would require two equivalent signals to disagree. If every
literal of a clause is impossible, the formula is unsatisfiable. Otherwise
the remaining checks and CDCL search use the unmodified formula.

[Sound.lean](Sound.lean) proves `Circuit.gateSound` and incorporates it into
`cdSolve_sound`. The proof checks logical consequences independently of the
gate traversal order. The handwritten Haskell port uses ordered maps and sets.
Sixteen shuffled circuit tests compare all six engines with exhaustive truth
tables, including removal of each required clause in turn.

## Search and verification

Lean and the generated Haskell share one search definition. The handwritten
Haskell port uses signed integers and persistent IntMaps. All three keep two
watched literals per non-unit clause and apply the following rules.

- **First-UIP learning.** Resolve backwards until one literal at the current
  decision level remains. Jump to the highest level among the other literals
  and assert the learned literal. At level zero, derive the empty clause.
- **VSIDS branching.** Multiply activity by 0.95 with integer rounding down
  after each conflict. Add 1,024 to each learned-clause variable. Choose the
  highest-scoring free variable. Uniform decay preserves rank, so the Lean
  implementation merges the updated variables with the remaining ranking. Stop at the first
  free candidate. When scores offer no candidate, resume scanning at the
  last unmet original clause. Backtracking resets that scan.
- **Phase saving.** On backtracking, remember each removed assignment.
  Reuse that polarity on future decisions. Before a variable has a saved
  phase, use the sign suggested by its learned or original clause.
- **Database reduction.** Every 64 conflicts, consider learned clauses from
  the previous batch that span more than two decision levels. Remove both
  watches and clear the literal list unless a live assignment depends on the
  clause. Reconsider protected clauses at the next sweep. Keep proof indices
  and the resolution log for replay. This bounds neither the proof log nor
  the memory used by intermediate resolvents.
- **Adaptive restarts.** Track the number of distinct levels per learned clause
  with two exponential moving averages (weights 1/8 and 1/64). After at least
  32 conflicts, restart at level zero if the fast average exceeds the slow
  one by 25% and the usual jump would stay above zero. Retain learned clauses
  and activity. MiniSat uses its own simplifying solver.

Lean proves `cdSolve_sound` for the executable Lean definition. A returned
1 means an assignment satisfies the input, and a returned 2 means no such
assignment exists. The solver can prove UNSAT by structural hashing or counting.
For CDCL it checks a model against the original formula or replays a
resolution derivation from the original clauses. The search has a 100 million
step cap. A failed check or exhausted budget returns 0 (UNKNOWN). Soundness
does not imply this search always decides. The earlier [complete DPLL proof](Proof.lean)
is preserved. File parsing, compilation, code generation, the Haskell runtime
and the handwritten port remain outside the Lean theorem.

## Reproduce from the repository root

Use Lean 4.36.0, GHC 9.14.1, Apple Clang, zlib and Python 3. The build pins
[MiniSat](https://github.com/niklasso/minisat/tree/37dc6c67e2af26379d88ce349eb9c4c6160e8543)
and applies two C++ declaration fixes for Apple Clang. Install CaDiCaL 3.1.0
and Kissat 4.0.4 on PATH as `cadical` and `kissat` to match this run.

```sh
sh bench/sat/build.sh
curl -fL https://zenodo.org/records/11579848/files/sat-competition-2002-industrial-benchmarks.zip -o build/sat/data.zip
python3 -B bench/sat/test.py
python3 -B bench/sat/prepare.py
python3 -B bench/sat/full.py
python3 -B bench/sat/check_exact.py
python3 -B bench/sat/summary.py
python3 -B bench/sat/families.py build/sat/full.csv
python3 -B bench/sat/compare.py build/sat/full.csv build/sat/coverage.svg
```

The harness checks the published MD5, validates counts and variable bounds,
removes comments and normalizes whitespace without changing clause or literal
order. Only feed the canonical files to the executables. Each CSV row includes
the SHA-256 of those bytes. To check the recorded matrix without rebuilding,
run `python3 bench/sat/summary.py bench/sat/full.csv`.

Run `python3 bench/sat/compare.py` for the per-engine lists of gains and losses.
