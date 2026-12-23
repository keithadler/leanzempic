# Verified SAT decisions on the full 2002 industrial track

[Lean CDCL](Cdcl.lean) · [Soundness proof](Sound.lean) · [Handwritten Haskell](Manual.hs) · [Full results](full.csv) · [Earlier DPLL sample](DPLL.md)

All 183 formulas from the [SAT Competition 2002 industrial archive](https://zenodo.org/records/11579848)
were submitted to each of four solvers. This comparison covers that track only.

## Results

![Solved before and after the search changes](coverage.svg)

| Engine | SAT | UNSAT | Solved | Timeout | Unknown | Error | Shared median (ms) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lean | 36 | 68 | 104 | 79 | 0 | 0 | 36.09 |
| Leanzempic | 43 | 70 | 113 | 70 | 0 | 0 | 51.14 |
| Haskell | 40 | 64 | 104 | 79 | 0 | 0 | 56.53 |
| MiniSat | 57 | 59 | 116 | 67 | 0 | 0 | 8.05 |

The shared median covers the 74 inputs that all four engines solved.
Leanzempic solved 43 SAT and 70 UNSAT instances. It shared 88 solves with
MiniSat, finished 25 that MiniSat missed and missed 28 that MiniSat finished.
All overlapping verdicts agreed.

| Engine | Before | Now | Gained | Lost |
|---|---:|---:|---:|---:|
| Lean | 56 | 104 | 48 | 0 |
| Leanzempic | 67 | 113 | 48 | 2 |
| Haskell | 57 | 104 | 48 | 1 |
| MiniSat | 120 | 116 | 1 | 5 |

The [previous run](phase.csv) included phase saving, database reduction and
ranked selection. The comparison checks input hashes and answers before
counting gains. All 48 gains for Leanzempic were in the `rand_net` family.
The two lost solves were `ca064` and `fpga_routing-9symml_gr_2pin_w6`.
On the 51 problems all four finished in both runs, Leanzempic's median
changed from 31.64 to 31.17 ms. MiniSat was unchanged, and its solve count
also varied. The three-solve gap is sensitive to the one-second cutoff.

Shared median is the median end-to-end time on instances all four solved.
It excludes timeouts. Solved count is the primary comparison. Each instance
ran once per engine with a one-second wall limit after two trivial warmups.
The harness launched four single-threaded processes together for each instance,
rotating launch order. Times include startup, parsing, search, validation where
implemented and exit. They exclude archive processing. These measurements are
sensitive to contention and differ from the earlier serial DPLL sample.
A timeout provides no verdict.

## Verified circuit preprocessing

Before CDCL, all three implementations try structural hashing on formulas
with no unit or empty clauses and exactly one clause longer than three
literals. The check uses the formula alone. It recognizes a signed AND gate
from one ternary clause and two binary clauses. Gates with matching inputs
in either order have equivalent outputs. Hash collisions alone never merge
two gates. The checker uses pairs of clauses to show that setting an output
selector to true would require two equivalent signals to disagree. If every
literal of a clause is impossible, the formula is unsatisfiable. Otherwise
the original CDCL search runs on the unmodified formula.

[Sound.lean](Sound.lean) proves `Circuit.gateSound` and incorporates it into
`cdSolve_sound`. The proof checks logical consequences independently of the
gate traversal order. The handwritten Haskell port uses ordered maps and sets.
Sixteen shuffled circuit tests compare all four engines with exhaustive truth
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
  highest-scoring free variable. Uniform decay preserves rank, so only
  variables bumped by the learned clause need reinsertion. Stop at the first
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
assignment exists. The checker evaluates the original formula or replays a
resolution derivation from the original clauses. The search has a 100 million
step cap. A failed check or exhausted budget returns 0 (UNKNOWN). Soundness
does not imply this search always decides. The earlier [complete DPLL proof](Proof.lean)
is preserved. File parsing, compilation, code generation, the Haskell runtime
and the handwritten port remain outside the Lean theorem.

## Reproduce from the repository root

Use Lean 4.36.0, GHC 9.14.1, Apple Clang, zlib and Python 3. The build pins
[MiniSat](https://github.com/niklasso/minisat/tree/37dc6c67e2af26379d88ce349eb9c4c6160e8543)
and applies two C++ declaration fixes for Apple Clang.

```sh
sh bench/sat/build.sh
curl -fL https://zenodo.org/records/11579848/files/sat-competition-2002-industrial-benchmarks.zip -o build/sat/data.zip
python3 -B bench/sat/test.py
python3 -B bench/sat/prepare.py
python3 -B bench/sat/full.py
python3 -B bench/sat/summary.py
python3 -B bench/sat/compare.py build/sat/full.csv build/sat/coverage.svg
```

The harness checks the published MD5, validates counts and variable bounds,
removes comments and normalizes whitespace without changing clause or literal
order. Only feed the canonical files to the executables. Each CSV row includes
the SHA-256 of those bytes. To check the recorded matrix without rebuilding,
run `python3 bench/sat/summary.py bench/sat/full.csv`.

Run `python3 bench/sat/compare.py` for the per-engine lists of gains and losses.
