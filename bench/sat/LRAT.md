# Checking industrial UNSAT proofs with Leanzempic and Tenet-SAT

[Tenet-SAT](https://github.com/keithadler/tenet-sat/tree/72937481548301c1d91bb9e144927fb1fa1bf402)
checks an existing proof that a formula has no satisfying assignment. The
[six solvers](README.md) have to discover the answer. We compare checkers
separately so no solver gets credit for an answer it was handed.

## Results

![Median checking time by proof size](lrat.svg)

All three configurations verified **81 of 81** proofs in both runs. The
chart and medians use the first run. Leanzempic finished ahead of the
default Tenet-SAT configuration on 65 files in each run.

| Checker | Median | Total | Repeat total | Median below 1 MB (27) | Median at least 1 MB (54) |
|---|---:|---:|---:|---:|---:|
| Leanzempic | 39.02 ms | 4.929 s | 4.896 s | 11.35 ms | 59.20 ms |
| Tenet-SAT, one worker | 85.22 ms | 7.455 s | 7.413 s | 46.97 ms | 98.68 ms |
| Tenet-SAT, default | 79.11 ms | 6.383 s | 6.375 s | 49.79 ms | 88.19 ms |

Leanzempic took 15.015 s in the [previous run](lrat_before.csv). On the
54 larger proofs its total dropped from 14.356 s to **4.580 s**. Tenet-SAT
took 4.933 s by default on those same files in the first rerun.

[First run](lrat_times.csv) · [Repeat](lrat_repeat.csv)

The size split uses 1,000,000 proof bytes and is descriptive. Startup
contributes to the small-file timings. This run does not isolate the
speed of either verification algorithm. On these 81 formulas the original
Leanzempic solver returned UNSAT on 65 and timed out on 16. The additional
16 checked proofs do not change its solver score.

[Proof manifest](lrat_inputs.csv) · [Per-process timings](lrat_times.csv) · [Summary script](lrat_summary.py)

## What ran

* CaDiCaL 3.1.0 ran once per normalized formula across all 183 inputs with
  text LRAT output and a one-second limit, one process at a time. It returned
  58 SAT, 81 UNSAT and 44 timeouts. Only the 81 complete UNSAT proofs
  (347,534,452 bytes) entered the checker comparison. This separate generation
  pass changes both logging and concurrency from the solver race.
* Every checker received the same SHA-256 checked formula and proof files.
  Each ran once per pair in a fresh process with a five-second wall limit,
  rotating the order across formulas. Timings include startup, file reads,
  parsing, verification and exit. Proof generation is excluded. The .NET
  release build used one worker or the machine default of eight. The GHC
  build used one capability with a 48 MiB allocation area, a 256 MiB
  minimum old generation and the periodic RTS timer disabled. The external
  five-second timeout still applies.
* The new reader scans decimal fields directly and builds clauses in reverse
  literal order, preserving clause and hint order. Fields are limited to
  unsigned 32-bit magnitudes on a 64-bit host. The generated machine-word
  backend has space for doubled IDs and encoded literals. Lean stores one
  timestamp and polarity per variable in a single word. Inlining the update
  avoids copying the assignment array for each hint. The timings include
  all these changes together.
* The [Lean kernel](LratBench.lean) checks reverse unit propagation (RUP).
  It assumes the proposed clause is false, follows the cited clauses in
  order and requires a conflict. It checks deletions and requires a final
  empty clause. The [Haskell reader](LratMain.hs) targets canonical DIMACS
  and text LRAT with consecutive addition IDs and positive hints. It does
  not implement general RAT steps or binary LRAT. This experimental checker
  has no formal soundness proof. The [CDCL theorem](Sound.lean) covers a
  different checker. Use this harness only on trusted benchmark inputs.

## Reproduce

From the repository root, follow the [SAT preparation instructions](README.md#reproduce-from-the-repository-root)
through the manifest generation step. Use Lean 4.36.0, GHC 9.14.1,
CaDiCaL 3.1.0 and .NET 10. Then run

```sh
git clone https://github.com/keithadler/tenet-sat.git build/sat/tenet
git -C build/sat/tenet checkout 72937481548301c1d91bb9e144927fb1fa1bf402
dotnet build build/sat/tenet/src/TenetSat -c Release
lake env lean bench/sat/LratBench.lean
ghc -O2 -rtsopts -with-rtsopts="-V0 -A48m -O256m" -iruntime -ibuild/sat -outputdir build/sat/lobj bench/sat/LratMain.hs -o build/sat/check-lrat
python3 bench/sat/lrat_test.py
python3 bench/sat/lrat_inputs.py --replay
python3 bench/sat/lrat_test.py --corpus
python3 bench/sat/lrat_compare.py
python3 bench/sat/lrat_summary.py build/sat/lrat/generation.csv build/sat/lrat/times.csv
```

The corpus test removed the final conflict hints from every proof. The
generated checker rejected all 81 damaged copies.

Replay regenerates the recorded proofs with a longer generation limit and
checks their byte lengths and hashes. Omit `--replay` to repeat the timed
183-input generation pass instead. The exact proof set can change near the
deadline. Run `python3 bench/sat/lrat_summary.py` without arguments to
summarize the supplied measurements. Add `--graph` before the optional input paths to
regenerate `bench/sat/lrat.svg` from the timings.
