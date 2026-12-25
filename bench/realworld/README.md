# Seven upstream Lean benchmarks on Lean 4.36

These programs come from [Lean's benchmark suite at f72c35b3](https://github.com/leanprover/lean4/tree/f72c35b3f637c8c6571d353742168ab66cc22c00/tests/bench).
The workload authors are external. Leanzempic maintains the adapters and ran this comparison locally.
The source snapshot is from Lean 4.29.1 and both compilers here use **Lean 4.36.0**.

## Reproduce

From the repository root with the [prerequisites](../../README.md#prerequisites) installed, run

```sh
tools/zempic doctor
python3 bench/realworld/compare.py --smoke
python3 bench/realworld/compare.py --rounds 5
```

The second command stops after checking the fixtures. The third includes those
checks and writes raw samples, versions, answers, system load and the source
digest to `build/realworld/measurements.json`. Use `--output FILE` to keep separate
runs. No network access is needed once the toolchains are installed.

For another machine, open **Actions → CI → Run workflow**, enable
**Time all seven upstream Lean workloads and save the samples**, and run.
Each successful measurement uploads a JSON artifact named for the runner OS and
commit. Hosted runners may also have variable load. Routine pushes to main and
pull requests only check the fixtures and adapter regeneration.

[Original sources](upstream/) and [pure adapters](src/) are checked in.
[adapt.py](adapt.py) replaces I/O with numeric results and runs binary trees
serially. The harness compiles the same namespaced definitions into two
executables using Lean's C backend with `leanc -O3` and Leanzempic auto mode
with fusion and `tools/zghc` (GHC -O2, default RTS `-A256m -O1g`).

[Fixture checks](verify.py) use published answers for five programs. Quicksort
normally prints nothing on success, so the adapter counts successful sorts.
For checkpointed maps there is no published answer and the expected counts
follow from the checkpoint interval. One constant-fold iteration uses the
original depth of 15. At [larger sizes](sizes.json) the native warm-up supplies
the reference answer. Both programs must agree on every invocation. This
checks observable outputs and cannot rule out a shared adapter bug.

## Local run on macOS arm64 with GHC 9.14.1

Both backends passed all seven fixture checks and agreed on all seven larger
inputs. **Heavy system load makes these timings unsuitable for speed claims.**
One-minute load averages ranged from 54 to 199 at the start of sampling.
The table records median wall time in milliseconds, including process startup,
after one warm-up per backend and three measured pairs with alternating order.
Compilation is excluded. See [all samples](measurements-4.36.json).

![Individual timings and medians for both backends](../../docs/upstream.svg)

Regenerate the chart from the checked-in samples with `python3 docs/upstream_chart.py`.

| Program | Input | Native Lean (ms) | Leanzempic (ms) |
|---|---:|---:|---:|
| Binary trees | 19 | 2,720 | 2,924 |
| Constant folding | 500 | 2,455 | 2,262 |
| Symbolic differentiation | 10 | 1,383 | 2,272 |
| Quicksort | 300 | 1,883 | 2,009 |
| Red-black map | 2,000,000 | 1,559 | 1,153 |
| Checkpointed map | 2,000,000 | 1,694 | 1,888 |
| Union-find | 3,000,000 | 20,580 | 32,350 |

The [historical report](RESULTS.md) used separate executables and a different
timing method. Run the current harness on an idle host for performance comparisons.

## Standard-library maps

Run `python3 bench/realworld/compare.py --stdlib --rounds 5` to compare
compiled Lean and Leanzempic on the installed Lean toolchain’s `Std.TreeMap`
and `Std.HashMap`. The [driver](Maps.lean) is local. The map implementations
come directly from Std. Both receive the same sequence of inserts and updates,
followed by key-weighted lookups including an absent key. Python computes the
expected checksum independently using a dictionary before timing the binaries.

`--stdlib --smoke` checks 0, 1, 4,092, 4,093, 4,094 and 16,375 inserts.
The timed run uses 250,000 inserts with 4,093 distinct keys. Every sample
must match the reference. Results go to `build/realworld/maps.json`.
The source digest covers imports and driver code. The Lean version and commit
identify the imported library. This workload measures a particular mix of
updates and lookups and does not characterize every map operation.

### Local validation on Lean 4.36.0 and GHC 9.14.1

Both map implementations matched the independent checksum of 2,080,644,424,043
in every 250,000-insert run. The one-minute load average was 60 on this macOS
arm64 host. Treat the [five paired samples](maps-4.36.json) as provisional.
The HashMap gap deserves a repeat on a quiet machine before profiling.

| Library | Native Lean median (ms) | Leanzempic median (ms) |
|---|---:|---:|
| Std.TreeMap | 126.18 | 184.47 |
| Std.HashMap | 21.68 | 92.18 |

## Short-process comparison

Lean 4.36.0 and GHC 9.14.1 on macOS arm64. Each sample launches a new
process. One warm-up per implementation precedes 21 pairs with alternating
order. Medians include process startup and exclude compilation. The default
large-nursery settings remain available for long-running services. These
numbers use list fusion and the opt-in single-threaded short profile
(`-A8m -O16m -V0 -xr4G`). The last flag reduces GHC's initial virtual
address reservation. Do not use this profile for large heaps or workloads
requiring timer-driven scheduling.

| Workload | Input | Native Lean (ms) | Leanzempic (ms) | Ratio |
|---|---:|---:|---:|---:|
| Std.HashMap | 250,000 | 6.180 | 7.140 | 1.155 |
| HashMap inserts from the chart | 3,000,000 | 67.795 | 76.684 | 1.131 |
| Shared array with insertion sort | 3,000 | 7.283 | 8.031 | 1.103 |
| Std.TreeMap control | 250,000 | 40.377 | 21.718 | 0.538 |

The [map samples](maps-short.json) and [collection samples](collections-short.json)
include source digests, load and answers. Every result was checked against
a Python reference. The shared-array program is the existing `array_misc`
workload including the other array operations in its checksum. These results
do not imply a bound on every shared array or every host.

```sh
ZEMPIC_RTS=short python3 -B bench/realworld/compare.py --stdlib --rounds 21
ZEMPIC_RTS=short python3 -B bench/realworld/compare.py --collections --rounds 21
```
