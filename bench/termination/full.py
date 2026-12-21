"""Rebuild deterministic candidate sets, verify every bit and time all engines."""
import csv
import argparse
import targeted
from expanded import discover, validate_file
import random
import statistics
import subprocess
from pathlib import Path
from plans import propose
from tpdb import DB, REV, ROOT, parse

OUT = ROOT / "build/termination/full"
METHODS = ("additive", "polynomial", "matrix", "dp", "plan", "extended", "target", "loop")
ENGINES = {"Lean": [ROOT / ".lake/build/bin/fullcheck"],
           "Generated": [OUT / "check", "generated"],
           "Manual": [OUT / "check", "manual"]}
SIZE = 256


def candidates(method, width):
    rng = random.Random(2407 + METHODS.index(method))
    for k in range(SIZE):
        row = []
        for i in range(width):
            a = b = v = m = d = 0
            u = rng.randrange(8)
            if method == "additive":
                u = (k // (16**i)) % 16 + 1 if i < 2 else (1 if k < 128 else u)
            if method == "polynomial":
                a = rng.randrange(3)
            if method == "matrix":
                a = 0 if k < 192 else rng.randrange(3)
                b, v = rng.randrange(4), rng.randrange(4)
                if k < 64:
                    u = 0
            if method == "dp":
                m, d = rng.randrange(3), rng.randrange(8)
                if k < 64:
                    u = 0
                elif k < 160:
                    m = 1
                elif k >= 208:
                    a = rng.randrange(2)
            row.append((a, b, u, v, m, d))
        yield row


def oracle(rules, t, dp):
    # Compose left to right, opposite to both compiled checkers.
    def form(w, mark=False):
        a, b, u, v = 1, 0, 0, 0
        if mark:
            a, u = t[w[0]][4:]
            w = w[1:]
        for i in w:
            p, q, x, y, _, _ = t[i]
            a, b, u, v = a*(p+1), a*q+b, a*x+b*y+u, y+v
        return a, b, u, v

    heads = None
    for l, r in rules:
        if not l:
            return False
        a, b, u, v = form(l)
        p, q, x, y = form(r)
        if a < p or b < q or u < x + int(not dp) or v < y:
            return False
        if dp:
            if heads is None:
                heads = {lhs[0] for lhs, _ in rules if lhs}
            a, b, u, _ = form(l, True)
            for j, symbol in enumerate(r):
                if symbol in heads:
                    p, q, x, _ = form(r[j:], True)
                    if a < p or b < q or u <= x:
                        return False
    return True


def encode(row):
    return ",".join(map(str, row))


def write_cases(path, systems):
    with path.open("w") as f:
        for rules in systems:
            print(*(encode(l) + ">" + encode(r) for l, r in rules), file=f)


def validate(method, systems, tables):
    return [sum(1 << k for k, t in enumerate(tables) if oracle(rs, t, method == "dp"))
            for rs in systems]


def run(mode, path, table, method, answers):
    if method in ("extended","target"):
        method = "plan"
    lines = subprocess.check_output(ENGINES[mode] + [path, table, method], text=True).splitlines()
    if len(lines) != len(answers):
        raise ValueError("Wrong number of systems")
    times = []
    for i, line in enumerate(lines):
        got, ns = map(int, line.split())
        if got != answers[i]:
            raise ValueError((mode, method, i, got, answers[i]))
        times.append(ns)
    return times


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--replay", action="store_true", help="reuse saved proposal files")
    replay = parser.parse_args().replay
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=DB, text=True).strip()
    paths = sorted((DB / "SRS_Standard").rglob("*.xml"))
    if rev != REV or len(paths) != 1658:
        raise ValueError("Expected full pinned TPDB checkout")
    systems = [parse(p, indexed=True) for p in paths]
    width = max(i for rs in systems for pair in rs for w in pair for i in w) + 1
    print(len(paths), "systems, max alphabet", width, flush=True)
    file = OUT / "systems.txt"
    write_cases(file, systems)
    answers = {}
    tables = {}
    covered = set()
    for method in METHODS:
        tables[method] = OUT / (method + ".txt")
        if method == "plan":
            masks = validate_file(tables[method], systems) if replay else propose(OUT, file, systems)
        elif method in ("target","loop"):
            if not replay and method=="target":
                prior=[any(mask) for mask in zip(*answers.values())]
                targeted.discover(OUT,systems,prior)
            masks=targeted.validate(tables[method],systems,method=="loop")
            if method=="loop" and any(v and j in covered for j,v in enumerate(masks)):
                raise ValueError("Contradictory certificates")
        elif method == "extended":
            if not replay:
                discover(OUT,systems)
            masks = validate_file(tables[method], systems)
        else:
            batch = list(candidates(method, width))
            with tables[method].open("w") as f:
                for t in batch:
                    print(*(encode(c) for c in t), file=f)
            masks = validate(method, systems, batch)
        answers[method] = masks
        hits = {i for i, mask in enumerate(masks) if mask}
        print(method, len(hits), "new", len(hits-covered), "total", len(covered|hits), flush=True)
        covered.update(hits)
    samples = []
    for j in range(8):
        order = list(ENGINES)
        k = j % 3
        sample = {}
        for mode in order[k:] + order[:k]:
            sample[mode] = {m: run(mode, file, tables[m], m, answers[m]) for m in METHODS}
        print("round", j, {mode: round(sum(map(sum, s.values()))/1e6, 2)
                            for mode, s in sample.items()}, flush=True)
        if j:
            samples.append(sample)
    with (OUT / "results.csv").open("w") as f:
        writer = csv.writer(f)
        writer.writerow(["problem", "rules", "method", "accepted_mask_hex", "round",
                         *(name+"_ns" for name in ENGINES)])
        for i, p in enumerate(paths):
            for m in METHODS:
                for j, row in enumerate(samples):
                    writer.writerow([str(p.relative_to(DB)), len(systems[i]), m, hex(answers[m][i]),
                                     j+1, *(row[name][m][i] for name in ENGINES)])
    for m in (*METHODS, "total"):
        for mode in ENGINES:
            times = [sum(sum(row[mode][a]) for a in METHODS if m in ("total", a))/1e6
                     for row in samples]
            print(m, mode, *(round(v, 2) for v in (statistics.median(times), min(times), max(times))))


if __name__ == "__main__":
    main()
