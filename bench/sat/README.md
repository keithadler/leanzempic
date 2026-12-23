# Verified SAT decisions on the full 2002 industrial track

[Lean CDCL](Cdcl.lean) · [Soundness proof](Sound.lean) · [Handwritten Haskell](Manual.hs) · [Full results](full.csv) · [Earlier DPLL sample](DPLL.md)

All 183 formulas from the [SAT Competition 2002 industrial archive](https://zenodo.org/records/11579848)
were submitted to each of four solvers. This comparison covers that track only.

## Results

![Solved before and after the search changes](coverage.svg)

| Engine | SAT | UNSAT | Solved | Timeout | Unknown | Error | Shared median (ms) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lean | 36 | 20 | 56 | 127 | 0 | 0 | 30.91 |
| Leanzempic | 44 | 23 | 67 | 116 | 0 | 0 | 31.64 |
| Haskell | 41 | 16 | 57 | 126 | 0 | 0 | 31.93 |
| MiniSat | 59 | 61 | 120 | 63 | 0 | 0 | 5.39 |

All four engines finished 51 of the same instances. All overlapping verdicts agreed.
The [previous run](first-uip.csv) already included first-UIP learning, VSIDS
and adaptive restarts. The [original decision-cut run](decision-cut.csv)
is also available. The table below compares the current search with the
previous run on matching input hashes. MiniSat did not change between runs.

| Engine | Before | Now | Gained | Lost |
|---|---:|---:|---:|---:|
| Lean | 48 | 56 | 10 | 2 |
| Leanzempic | 55 | 67 | 13 | 1 |
| Haskell | 43 | 57 | 14 | 0 |
| MiniSat | 117 | 120 | 3 | 0 |

Leanzempic gained 13 solves and lost one. On the 41 inputs all four engines
finished in both runs, its median was essentially unchanged (20.20 → 20.23 ms).
The 51 shared solves this time include ten additional inputs.

Leanzempic and native Lean both lost `fpga_routing-example2_gr_rcs_w5`.
Native Lean also lost `ca128`. Each missed deadline persisted in three
isolated one-second retries, excluded from the table.

Shared median is the median end-to-end time on instances all four solved.
It excludes timeouts. Solved count is the primary comparison. Each instance
ran once per engine with a one-second wall limit after two trivial warmups.
The harness launched four single-threaded processes together for each instance,
rotating launch order. Times include startup, parsing, search, validation where
implemented and exit. They exclude archive processing. These measurements are
sensitive to contention and differ from the earlier serial DPLL sample.
A timeout provides no verdict.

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
