# Verified SAT decisions on the full 2002 industrial track

[Lean CDCL](Cdcl.lean) · [Soundness proof](Sound.lean) · [Handwritten Haskell](Manual.hs) · [Full results](full-10s.csv) · [Earlier DPLL sample](DPLL.md)

All 183 formulas from the [SAT Competition 2002 industrial archive](https://zenodo.org/records/11579848)
were submitted to each of six solvers. This comparison covers that track only.

[Separate Tenet-SAT comparison](LRAT.md) measures checking existing UNSAT proofs.

## Ten seconds per problem

Leanzempic solved **147 of 183**, gaining seven and keeping every previous
solve. That puts it third and 13 short of the 160 target. All six solvers
ran once per formula with a ten-second wall limit including startup and
parsing. Each wave started six processes with rotating launch order after
two warmups per solver.

![Ten-second SAT solve counts before and after the changes](coverage-10s.svg)

| Engine | Previous | SAT | UNSAT | Solved | Timeout | Shared median |
|---|---:|---:|---:|---:|---:|---:|
| Kissat | 165 | 61 | 105 | 166 | 17 | 34.39 ms |
| CaDiCaL | 162 | 60 | 102 | 162 | 21 | 42.68 ms |
| Leanzempic | 140 | 53 | 94 | 147 | 36 | 66.22 ms |
| Native Lean | 138 | 50 | 94 | 144 | 39 | 73.13 ms |
| MiniSat | 145 | 60 | 82 | 142 | 41 | 29.43 ms |
| Handwritten Haskell | 133 | 46 | 86 | 132 | 51 | 74.30 ms |

[Current run](full-10s.csv) · [Previous ten-second run](previous-10s.csv)

All 1,098 attempts ended in a decision or timeout. All overlapping answers
agreed, and exact arithmetic confirmed all 147 generated decisions. The
medians cover the same 101 inputs solved by all six engines in both runs.
Leanzempic’s median rose from 57.77 ms to 66.22 ms. All six medians rose,
including those of unchanged binaries, so these measurements cannot
isolate the effect of the code changes on latency.

Five new solves came from the DP family. The other two were `ca256` and
`fpga_routing-vda_gr_rcs_w7`. The W, IP and FIFO families account for 15 of
the 36 remaining timeouts. Kissat solved 12 of those 15.

<details>
<summary>Ten-second results by family</summary>

| Family | Inputs | Lean | Leanzempic | Haskell | MiniSat | CaDiCaL | Kissat |
|---|---:|---:|---:|---:|---:|---:|---:|
| `bart` | 21 | 21 | 21 | 21 | 21 | 21 | 21 |
| `bmc` | 10 | 8 | 7 | 6 | 9 | 9 | 9 |
| `ca` | 8 | 8 | 8 | 6 | 8 | 8 | 8 |
| `cache` | 2 | 0 | 0 | 0 | 2 | 1 | 2 |
| `comb` | 3 | 0 | 0 | 0 | 0 | 3 | 3 |
| `dp` | 22 | 17 | 17 | 10 | 19 | 20 | 20 |
| `f2clk` | 3 | 0 | 0 | 0 | 1 | 1 | 1 |
| `fifo` | 4 | 0 | 0 | 0 | 3 | 2 | 3 |
| `fpga_routing` | 32 | 24 | 28 | 23 | 31 | 31 | 32 |
| `homer` | 15 | 15 | 15 | 15 | 1 | 5 | 6 |
| `ip` | 4 | 0 | 0 | 0 | 4 | 4 | 4 |
| `med` | 4 | 3 | 3 | 3 | 3 | 4 | 4 |
| `rand_net` | 48 | 48 | 48 | 48 | 35 | 48 | 48 |
| `w` | 7 | 0 | 0 | 0 | 5 | 5 | 5 |

</details>

## Earlier one-second results

These [one-second measurements](full.csv) and the earlier ten-second
baseline used the solver at [290e96b](https://github.com/keithadler/leanzempic/tree/290e96b).
The sections below preserve those measurements for comparison.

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

## Earlier ten-second baseline

The [ten-second run](previous-10s.csv) used the same 183 inputs, six concurrent
processes and rotating launch order as the [one-second run](full.csv).
Each row compares two independent runs. The median uses the 108 problems
that all six solvers finished in the ten-second run.

| Solver | 1 s | 10 s | Gain | Shared median at 10 s |
|---|---:|---:|---:|---:|
| Kissat | 142 | 165 | +23 | 23.79 ms |
| CaDiCaL | 132 | 162 | +30 | 33.02 ms |
| MiniSat | 118 | 145 | +27 | 32.24 ms |
| Leanzempic | 135 | 140 | +5 | 58.09 ms |
| Native Lean | 120 | 138 | +18 | 56.88 ms |
| Handwritten Haskell | 121 | 133 | +12 | 63.47 ms |

Leanzempic retained all 135 previous solves. In the longer run it finished
132 by one second, 135 by two, 139 by five and 140 by ten. The remaining
43 timed out. All overlapping verdicts agreed across both runs.

## Earlier one-second solve counts by family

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

Native Lean and Leanzempic run the same revised Lean definition. The
handwritten Haskell baseline retains its earlier search and resolution
replay. MiniSat, CaDiCaL and Kissat remain independent. Each solver receives
only the formula. No instance names or results guide branching. Development
used the previous timeouts to test changes, so these are in-sample results.

Both Haskell drivers parse canonical DIMACS using strict ByteStrings and run
with GHC defaults adjusted by `-A16m -O256m`. Generated Haskell uses checked
machine words with an exact Natural retry on arithmetic overflow. The
[exact replay script](check_exact.py) separately checks completed answers
outside the timed comparison. It uses the same search with arbitrary-precision natural numbers.

## Verified counting

Each clause of more than two literals requires a true occurrence. Group
occurrences greedily, placing two in the same group only when the input
proves they cannot both be true. For example, the binary clause
`¬x ∨ ¬y` permits grouping `x` with `y`. If the groups are fewer than
the clauses demanding a true occurrence, no assignment satisfies the input.

[The proof](Sound.lean) shows that each satisfied demand increases the
number of occupied groups. It counts occurrences even when a literal
appears repeatedly. The check limits grouping to 1,024 occurrences to
control the cost of pairwise comparisons. For larger formulas without unit or empty clauses, when
demand volume does not exceed the variable count, Lean also tries a local
check. A greedy clique of mutually exclusive literals proposes a subset of
demands. The proof checks the packing inequality on the selected original
clauses, independently of how the clique was found. Solver code receives only the variable count and clauses.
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
the solver continues with counting and search.

[Sound.lean](Sound.lean) proves `Circuit.gateSound` and incorporates it into
`cdSolve_sound`. The proof checks logical consequences independently of the
gate traversal order. The handwritten Haskell port uses ordered maps and sets.
Sixteen shuffled circuit tests compare all six engines with exhaustive truth
tables, including removal of each required clause in turn.

## Search and verification

The revised Lean solver uses the following search rules.

- **Preprocessing.** For formulas containing a unit clause, eliminate forced
  variables and try bounded Davis–Putnam elimination. Reject non-unit
  eliminations that increase the clause count or produce a clause longer
  than 12 literals. Reconstruct eliminated assignments in reverse order.
- **Propagation.** Binary clauses give direct implications. Longer clauses
  use two watched literals. Level-zero assignments record permanent reasons.
- **First-UIP learning.** Track only variables in the conflict, stop when
  one current-level literal remains and remove lower-level assumptions
  whose reasons follow from the retained cut. Backjump to the highest
  remaining lower level. Propagation hints record each removed assumption.
- **VSIDS branching.** An indexed max-heap selects an unassigned variable.
  Bump learned variables and up to 32 variables from the propagation trace.
  Increase the bump by a factor of 100/95 with integer rounding, periodically
  rescaling all scores. Save phases on undo. New heap decisions start false.
- **Database reduction.** Every 512 conflicts revisit older learned clauses
  spanning more than three levels. Keep live reasons and preserve proof IDs.
- **Restarts.** Compare fast and slow moving averages of the number of
  distinct decision levels. Restart after at least 32 conflicts if the fast
  average is over 10% higher, or at age 256, when the jump would stay
  above level zero.

Lean proves `cdSolve_sound` for the executable Lean definition. A returned
1 means an assignment satisfies the input, and a returned 2 means no such
assignment exists. The solver can prove UNSAT by structural hashing or counting.
For CDCL it checks a model against the original formula or replays
a propagation proof from the original clauses. To check a learned clause,
assume its literals false, verify each implication against its cited reason
and require a falsified clause. A final empty clause proves UNSAT. The
proof covers this internal checker independently of the experimental LRAT
file reader. The search has a 100 million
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
python3 -B bench/sat/full.py --seconds 10
python3 -B bench/sat/check_exact.py build/sat/full-10s.csv
python3 -B bench/sat/summary.py build/sat/full-10s.csv
python3 -B bench/sat/families.py build/sat/full-10s.csv
python3 -B bench/sat/compare.py --ten build/sat/full-10s.csv build/sat/coverage-10s.svg
```

The harness checks the published MD5, validates counts and variable bounds,
removes comments and normalizes whitespace without changing clause or literal
order. Only feed the canonical files to the executables. Each CSV row includes
the SHA-256 of those bytes. To check the recorded matrix without rebuilding,
run `python3 bench/sat/summary.py bench/sat/full-10s.csv`.

Run `python3 bench/sat/compare.py --ten` for the per-engine lists of gains and losses.
