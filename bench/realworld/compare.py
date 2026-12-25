#!/usr/bin/env python3
"""Build the pinned third-party workloads, verify both backends and report paired medians."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import tempfile
import sys
import time

from verify import NAMES, fixture

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = ROOT / "build" / "realworld"
ENGINES = ("native", "generated")


MAPS = ("Std.TreeMap", "Std.HashMap")
COLLECTIONS = ("hashmap", "array_misc")


def collections_source():
    sys.path.insert(0, str(ROOT / "garden"))
    from programs import P
    parts = []
    for i, name in enumerate(COLLECTIONS):
        body = "\n".join(line for line in P[name].splitlines() if not line.startswith("import "))
        parts.append(f"namespace Test{i}\n{body}\nend Test{i}\n")
    return "".join(parts) + "def benchEntry (i n : Nat) := if i == 0 then Test0.entry n else Test1.entry n\n"


def collections_answer(name, n):
    if name == "hashmap":
        return n * (n + 1) // 2 + sum(3 * k + 1 for k in range(min(17, n + 1)))
    xs = [(7 * i) % 11 for i in range(n + 5)]
    return (xs[-1] + len(xs) - 1 + next(i for i, x in enumerate(xs) if x > 3)
            + sum(i + x for i, x in enumerate(xs)) + min(xs) + sum(xs) + len(xs))



def map_answer(n):
    # An independent dictionary model. Key 4093 is deliberately absent.
    table = {i % 4093: i + 1 for i in range(n)}
    return sum((k + 1) * table.get(k, 0) for k in range(4094))


def source(names):
    bodies = []
    for i, name in enumerate(names):
        text = (HERE / "src" / (name + ".lean")).read_text()
        bodies.append(f"namespace Work{i}\n{text}\nend Work{i}\n")
    cases = "".join(f"  | {i} => Work{i}.entry n\n" for i in range(len(names)))
    return "\n".join(bodies) + "\ndef benchEntry (i n : Nat) : Nat :=\n  match i with\n" + cases + "  | _ => 0\n"


def build(d, names):
    # One bundle per backend. Both see exactly the same pure definitions.
    imports = "import Std.Data.TreeMap\nimport Std.Data.HashMap\n" if names == MAPS else ""
    if names == COLLECTIONS:
        imports = "import Std.Data.HashMap\n"
        body = collections_source()
    else:
        body = (HERE/"Maps.lean").read_text() if names == MAPS else source(names)
    (d / "Native.lean").write_text(imports + body + """
def main (args : List String) : IO Unit := do
  IO.println (benchEntry args[0]!.toNat! args[1]!.toNat!)
""")
    (d / "Emit.lean").write_text(imports + 'import Zempic\nset_option zempic.fuse true\n' + body +
                                 f'\n#zempic benchEntry to "{d}/Workloads.hs"\n')
    (d / "Main.hs").write_text("""module Main where
import System.Environment (getArgs)
import Workloads (z_benchEntry)
main :: IO ()
main = do
  [i,n] <- getArgs
  print (z_benchEntry (read i) (read n))
""")
    for cmd in [
        ["lean", "-c", d/"native.c", d/"Native.lean"],
        ["leanc", "-O3", "-o", d/"native", d/"native.c"],
        ["lake", "env", "lean", d/"Emit.lean"],
        [ROOT/"tools/zghc", f"-i{d}", "-outputdir", d/"obj", d/"Main.hs",
         "-o", d/"generated", "+RTS", "-M6g", "-RTS"],
    ]:
        subprocess.run(cmd, check=True, cwd=ROOT, timeout=1200)
    return hashlib.sha256((imports + body).encode()).hexdigest()


def sample(exe, index, size):
    start = time.perf_counter_ns()
    output = subprocess.check_output([exe, str(index), str(size)], text=True, timeout=180)
    ms = (time.perf_counter_ns() - start) / 1e6
    if not output.strip().isdecimal():
        raise ValueError(f"invalid output from {exe}: {output!r}")
    return output.strip(), ms


def pair(d, index, size, order, expected=None, names=NAMES):
    times = {}
    for engine in order:
        out, ms = sample(d/engine, index, size)
        if expected is None:
            expected = out
        if out != str(expected):
            raise ValueError(f"{names[index]}({size}) on {engine}: {out} != {expected}")
        times[engine] = ms
    return expected, times


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=5)
    parser.add_argument("--smoke", action="store_true", help="only check upstream fixture sizes")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--collections", action="store_true", help="run the chart HashMap and shared insertion sort rows")
    group.add_argument("--stdlib", action="store_true", help="exercise the toolchain's Std maps")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    names = MAPS if args.stdlib else COLLECTIONS if args.collections else NAMES
    if args.output is None:
        args.output = BUILD / ("maps.json" if args.stdlib else "collections.json" if args.collections else "measurements.json")
    if args.rounds < 1:
        parser.error("rounds must be positive")
    BUILD.mkdir(parents=True, exist_ok=True)
    sizes = json.loads((HERE/"sizes.json").read_text())
    sizes.update(hashmap=3000000, array_misc=3000)
    subprocess.run(["lake", "build", "Zempic"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(dir=BUILD) as tmp:
        d = Path(tmp).relative_to(ROOT)
        data = {"lean": subprocess.check_output(["lean", "--version"], text=True).strip(),
                "ghc": subprocess.check_output(["ghc", "--numeric-version"], text=True).strip(),
                "platform": platform.platform(), "rts": os.getenv("ZEMPIC_RTS") or "-A256m -O1g",
                "source_sha256": build(d, names), "results": {}}
        if data["rts"] == "short":
            data["rts"] = "-A8m -O16m -V0 -xr4G"
        for i, name in enumerate(names):
            if args.collections:
                cases = [(n, collections_answer(name, n)) for n in (0, 1, 16, 17, 18, 127)]
            elif args.stdlib:
                cases = [(n, map_answer(n)) for n in (0, 1, 4092, 4093, 4094, 16375)]
            else:
                cases = [fixture(name)]
            for arg, expected in cases:
                pair(d, i, arg, ENGINES, expected, names)
                print(f"{name}: both backends matched fixture at {arg}", flush=True)
        if args.smoke:
            return
        for i, name in enumerate(names):
            size = 250000 if args.stdlib else sizes[name]
            expected = map_answer(size) if args.stdlib else None
            if args.collections:
                expected = collections_answer(name, size)
            expected, _ = pair(d, i, size, ENGINES, expected, names)
            row = {"size": size, "answer": expected, "samples_ms": [], "load": os.getloadavg()}
            for j in range(args.rounds):
                order = ENGINES if (i+j) % 2 == 0 else ENGINES[::-1]
                _, times = pair(d, i, size, order, expected, names)
                row["samples_ms"].append(times)
            row["median_ms"] = {e: median(t[e] for t in row["samples_ms"]) for e in ENGINES}
            data["results"][name] = row
            print(name, row["median_ms"], flush=True)
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(data, indent=2) + "\n")
        print(args.output)


if __name__ == "__main__":
    os.chdir(ROOT)
    main()
