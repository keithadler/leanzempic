# Checking string rewrite termination

For the full 1,658-system experiment see [the benchmark and replay guide](FULL.md).

## Minimal example

A small, standalone experiment inspired by [CeTA](https://isafor-ceta.uibk.ac.at/).
A solver proposes a natural number for each of three symbols. The checker
accepts only if replacing a left side by its right side **strictly decreases**
the total weight. For example, with weights (5, 2, 1), the rules
`a → bb`, `b → c` and `c → ε` terminate even though the first expands the word.
The total falls by at least one at each step, including inside any surrounding
text. A rejection means the certificate failed. The system may still terminate.

[Termination.lean](Termination.lean) defines the checker, the rewrite relation
and the proof `termination_sound` of well-foundedness. Leanzempic emits the
checker and batch loop in exact mode. Trusting the generated executable also
requires trusting translation, runtime, compiler and input handling. The proof
covers the Lean checker. This format supports neither general term rewriting
nor CeTA's certificate format.

## Run from the repository root

Use Lean 4.36.0, GHC 9.14.1 and Python 3.

```sh
sh bench/termination/build.sh
build/termination/check generated bench/termination/example.txt
build/termination/check manual bench/termination/example.txt
.lake/build/bin/termination bench/termination/example.txt
python3 bench/termination/run.py
```

Each input line has three natural weights for a, b and c, a candidate count N,
then zero or more rules like `a>bb`. Separate fields with single spaces. An
empty side is the empty word. Use N = 1 for one certificate. For a batch, the
checker adds each offset from N − 1 down to zero to all three weights.
Each output row gives the accepted count and checking time in nanoseconds.
The example gives counts 1, 0, 0. The second certificate fails on equality.
The last system cycles. Use trusted, reasonably sized inputs because parsing
and recursive word traversal have no resource limits.

## Benchmark design

The Python driver checks 2,304 single-rule cases and 1,000 seeded random cases
against a separate oracle that intersects integer bounds on the offset using
symbol counts. It also checks every timed result. The two GHC modes share
strict input constructors. [Handwritten Haskell](Main.hs) uses a strict
accumulator and its own arithmetic and control flow. Both use GHC -O2.
Native Lean uses Lake's release build. Timing excludes startup, parsing and
printing. Each round launches fresh processes in rotating order. The driver
discards one warmup round and reports seven measured rounds.

Each synthetic system has 64 rules. Most compare two eight-symbol words.
The mixed case changes the last rule to `a → bb` so exactly half the candidates
pass. Early rejection visits just one rule. Large weights start at 2^100.
These measure direct checking, without preprocessing repeated rules into
linear inequalities. They do not measure certificate discovery.

## Local results

macOS arm64, median milliseconds [minimum, maximum]. Each row uses the same
input for all three implementations.

| Workload | Candidates | Native Lean | Leanzempic | Handwritten Haskell |
|---|---:|---:|---:|---:|
| All pass | 50,000 | 84.38 [82.74, 85.42] | 143.66 [142.43, 146.01] | 207.55 [206.42, 211.24] |
| Half fail at last rule | 50,000 | 84.38 [82.97, 85.99] | 142.14 [140.02, 143.93] | 204.25 [203.43, 208.61] |
| Reject first rule | 3,000,000 | 87.07 [85.20, 88.43] | 143.31 [142.79, 146.06] | 229.31 [227.98, 231.50] |
| Large naturals | 2,500 | 235.17 [233.46, 241.13] | 28.93 [28.80, 29.47] | 29.36 [28.70, 29.79] |

Native Lean wins on small weights. On large naturals both Haskell implementations
take about one eighth of Lean's time and their timing ranges overlap.

## TermCOMP database benchmark

Use the [archived TPDB standard string problems](https://github.com/TermCOMP/TPDB/tree/bf19a3c906ac76a49251779e41c3adf144caa16c/SRS_Standard).
After building, run from the repository root with a fresh sparse checkout.

```sh
git clone --filter=blob:none --sparse https://github.com/TermCOMP/TPDB.git build/TPDB
git -C build/TPDB checkout bf19a3c906ac76a49251779e41c3adf144caa16c
git -C build/TPDB sparse-checkout set SRS_Standard
python3 -B bench/termination/tpdb.py
```

The importer preserves rule order, checks the shared variable at each rule's
tail and renames symbols in sorted order. Of 1,658 systems, 466 use two symbols
and 618 use three. We omit 574 with larger alphabets. The grid mode checks
all triples in {1,…,16}³, including repeated effective assignments for binary
systems where the third weight is unused. No early stopping on a valid triple.
The independent Python oracle computes counts using per-rule symbol differences.
Every implementation matched its count for every problem in every round.

| Implementation | Median ms | Range ms |
|---|---:|---:|
| Native Lean | 159.25 | 156.38–160.35 |
| Leanzempic exact | 249.77 | 247.76–254.75 |
| Handwritten Haskell | 401.14 | 399.13–407.76 |

Each round sums 1,084 per-system checking times including grid enumeration.
Seven rounds after warmup, rotating process order. The CSV in
`build/termination/tpdb.csv` records milliseconds per system per round.
Only Zantema_04/z085.xml and z101.xml have successful triples (336 total).
This primarily measures failed certificate attempts. The other systems remain
undecided. This is a local benchmark on competition inputs, with no claim of
official competition participation or comparison to full termination provers.

See the [full 1,658-system benchmark](FULL.md) for arbitrary alphabets, polynomial and matrix interpretations, and dependency pairs.
