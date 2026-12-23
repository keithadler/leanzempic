# Verified DPLL on SAT Competition instances

[SatBench.lean](SatBench.lean) implements a decision procedure for propositional CNF.
It discards satisfied clauses, removes falsified literals, propagates the first
unit clause and otherwise branches on the first remaining literal, trying its
satisfying value first. It returns a Boolean, without a model or proof trace.

[Proof.lean](Proof.lean) proves `dimacs_correct`. For any formula with variable
IDs in 1 through n, `solve n f = true` iff some assignment satisfies every clause.
Each branch removes a variable, so the fuel cannot run out prematurely.
The proof covers the Lean definitions. The file parser, extraction, runtime,
GHC and handwritten implementation remain outside that proof.
Only supply canonical files from the validated Python harness to the executables.
The Haskell driver uses the exact Natural backend and passes lists of lists
of generated literals through the erased interface.

## Reproduce from the repository root

On macOS with Apple Clang, zlib, Python 3, Lean 4.36.0 and GHC 9.14.1, run

```sh
sh bench/sat/build.sh
curl -fL https://zenodo.org/records/11579848/files/sat-competition-2002-industrial-benchmarks.zip -o build/sat/data.zip
python3 -B bench/sat/test.py
python3 -B bench/sat/run.py
python3 -B bench/sat/report.py
```

The build pins [MiniSat](https://github.com/niklasso/minisat/tree/37dc6c67e2af26379d88ce349eb9c4c6160e8543)
and adjusts two C++ declarations for Apple Clang. Its simplifying solver runs
with default preprocessing. The other three use the same DPLL algorithm without
clause learning. The test checks 68 small formulas against exhaustive enumeration.

## Competition sample

The harness checks the published MD5 of the [2002 industrial archive](https://zenodo.org/records/11579848).
It sorts all 183 instances by declared clause count, breaking ties by filename,
and takes the first 12. It preserves clause and literal order while normalizing
whitespace and stripping comments. This small-instance sample cannot establish
performance on the whole track.

Each solver gets two trivial warmups. Four rounds per instance rotate launch
order, with a one-second subprocess timeout per attempt. Times include startup,
reading canonical DIMACS, parsing, solving and exit. Download, decompression and
normalization are excluded. Process overhead can dominate the shortest cases.
The table gives median wall time in milliseconds when all four attempts finished.
A timeout gives no verdict. See [raw measurements](results.csv).

| Instance | Result | Lean | Leanzempic | Haskell | MiniSat |
|---|---|---:|---:|---:|---:|
| ca002 | UNSAT | 22.20 | 18.90 | 17.99 | 3.04 |
| ca004 | UNSAT | 27.44 | 18.69 | 18.71 | 3.43 |
| ca008 | UNSAT | 4 timeout(s) | 4 timeout(s) | 4 timeout(s) | 4.05 |
| dp02u01 | UNSAT | 23.61 | 18.45 | 18.51 | 3.08 |
| bmc1-23 | UNSAT | 4 timeout(s) | 4 timeout(s) | 4 timeout(s) | 4.02 |
| bmc1-4 | UNSAT | 4 timeout(s) | 4 timeout(s) | 4 timeout(s) | 4.02 |
| bart10 | SAT | 24.48 | 18.99 | 18.71 | 3.84 |
| dp02s02 | SAT | 37.45 | 29.96 | 43.47 | 3.85 |
| bart11 | SAT | 25.22 | 18.83 | 18.80 | 4.82 |
| bart13 | SAT | 626.43 | 773.57 | 916.52 | 4.48 |
| ca016 | UNSAT | 4 timeout(s) | 4 timeout(s) | 4 timeout(s) | 4.60 |
| bart12 | SAT | 25.18 | 19.49 | 19.15 | 4.18 |

All completed verdicts agreed. On the eight jointly solved instances, the
median across 32 launches per engine was 25.27 ms for native Lean, 19.05 ms
for Leanzempic, 19.00 ms for handwritten Haskell and 3.85 ms for MiniSat.
On bart13, native Lean beat both Haskell versions. MiniSat solved every case.
