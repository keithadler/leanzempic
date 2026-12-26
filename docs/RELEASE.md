# Leanzempic 1.0 qualification

**Status — pre-release.** A passing local test run is one part of qualification.
The release decision applies to one exact Git commit, including the generated
runtime and version metadata. The workflow has read-only permissions and cannot
create a release or move a tag.

## Scope

Qualify the pure Lean subset documented in [the support table](../README.md#what-is-supported-and-what-is-not)
using Lean 4.36.0, GHC 9.14.1 and 64-bit Linux and macOS. Keep the compiler,
runtime and generated files together. Regenerate Haskell on upgrades. The
experimental Core plugin, arbitrary IO, untested Lean versions and a stable ABI
for compiler internals are outside the proposed 1.0 contract.

## Automated checks

Run **Actions → Release qualification → Run workflow** on main. Record the
workflow URL and SHA. A failed, missing, skipped or cancelled required job
leaves the candidate unqualified. Inspect both platform logs and download
the artifacts for that SHA. Timing fluctuations alone do not fail CI.

| Evidence | Required outcome |
|---|---|
| Platform CI | Linux and macOS pass the library, runtime, command diagnostics, starter and existing regression suite. |
| Runtime and fixtures | Regenerating runtime files and upstream adapters produces identical content. |
| Language coverage | All 225 current garden programs pass at GHC -O2 with fusion. Check the results JSON for missing cases when the inventory changes. |
| Differential testing | Eight jobs cover seeds 1–128 with 16 generated functions apiece, each on five inputs. All 10,240 outputs must agree with Lean and all processes must succeed. |
| External code | Seven upstream fixtures match. Both Std map implementations agree with the independent dictionary model. Inspect the five-round samples from both hosts. |
| Translation | The kernel accepts the slice, arithmetic translation and shift theorems. GHC evaluates nine printed expressions. Native Lean and both generated paths match the byte and 256-case Nat oracles. |
| Captured arrays | Lean verifies capture guards and undo paths. Both loop implementations match Python in Lean, auto and exact mode. Boxed and Word runtime buffers preserve every tested snapshot. |
| Higher-order functions | Run 1,161 observations through the source, exact and word models, native Lean, printed core and both export modes with the typed path enabled and disabled. Check decoded recursion, callback overflow and legacy nested boxed calls. |

## Downstream review

The [previous baseline](https://github.com/keithadler/leanzempic/actions/runs/51818379248)
qualified commit `43b35d2` under the earlier automated checks. Its clean
checkout passed the starter on macOS arm64. The new local integration
passed 132 cases on Lean 4.36.0 and GHC 9.14.1. Independent user feedback
is pending. Neither a CI run nor using third-party code supplies that feedback.

From a fresh checkout of the candidate, run these commands with Git, Python 3,
elan and GHC available.

```sh
set -e
tools/zempic doctor
python3 tests/consumer.py
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/batteries.git build/batteries
python3 tests/adoption.py build/batteries build/adoption.json
```

The driver verifies the dependency revision and creates a separate Lake
project in a path containing spaces. It inserts zero to 1,024 items into
Batteries' pairing heap. Lean and generated Haskell must reproduce the entire
sorted sequence encoded in base 54, including duplicates. Digits are 1–53
with a leading 1. The independent Python model gives the following SHA-256
over the newline-joined decimal results, without a trailing newline.

```
dc4b28fd51f102fb86b93151a1ea10af4c90a5a3f3e84bce17311864518e96bf
```

Record the downstream reviewer's report with the exact commit, clean tree,
`adoption.json`, starter outcome, any setup workarounds and unresolved issues.
The automated workflow archives its own copy for each platform.

## Upgrade from the preview

Keep Lake and Cabal at matching versions. Both manifests specify 1.0.0
for qualification. Publication requires a separate reviewed tag.
Rebuild the Lake dependency and regenerate every exported module with the
matching runtime. Remove stale GHC objects from previous builds. Recheck
the application against Lean before enabling optional performance settings.

## Local reproduction

Run from the repository root with the documented prerequisites installed.
The complete qualification is intentionally more expensive than normal CI.

```sh
set -e
tools/zempic doctor
lake build Zempic
lake env lean tests/CheckProofs.lean
python3 tools/gen_runtime.py --check
python3 bench/realworld/adapt.py --check
python3 tests/fuzz_diagnostics.py
python3 tests/command.py
python3 tests/consumer.py
python3 tests/translation.py
python3 tests/nat_translation.py
python3 tests/captured.py
python3 tests/higher_order.py
python3 bench/realworld/compare.py --rounds 5
python3 bench/realworld/compare.py --stdlib --rounds 5
GARDEN_OPT=-O2 GARDEN_FUSE=1 GARDEN_SET=all sh tests/run.sh
python3 tools/fuzz.py 1 128 16
```

To replay a failing seed, run `python3 tools/fuzz.py SEED 1 16`. Keep its
generated Lean and Haskell driver, minimize the counterexample and add a
regression before accepting the fix. Replay a single garden case with
`GARDEN_FUSE=1 GARDEN_OPT=-O2 python3 garden/run.py bytearray`.

## Final review before publication

- Review open crashes, miscompilations and unsound behavior in the supported
  subset. Any unresolved case blocks release. Review the trust assumptions in
  [SOUNDNESS.md](../SOUNDNESS.md), especially the byte-copy implementation.
- Check the starter from a fresh checkout and record a downstream user's
  reproduction on a separate machine. Distinguish an externally authored
  workload from an independent reproduction.
- Review performance changes on quiet hosts against the last comparable run.
  Investigate regressions before making performance claims.
- Check the Lake and Cabal versions, changelog, upgrade notes and license.
  Rerun qualification if any files change. Publish the reviewed SHA only after
  recording the evidence and confirming main still points to that SHA.

The eight garden shards partition the sorted inventory by index modulo eight.
The checked arithmetic and update-guard proofs build with the library.
See [proof scope](../SOUNDNESS.md#checked-arithmetic-and-the-ownership-guard).
