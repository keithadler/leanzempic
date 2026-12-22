"""Compare ordered batch throughput against every mask from full.py --replay."""
import csv
import os
import statistics
import subprocess

from full import ENGINES, METHODS, OUT

WORKERS = 4
GRAIN = 4
ROUNDS = 7


def expected():
    # full.py writes rows in the original XML and systems.txt order.
    answers = {m: [] for m in METHODS}
    paths = {m: [] for m in METHODS}
    with (OUT / "results.csv").open() as source:
        for row in csv.DictReader(source):
            if row["round"] == "1":
                m = row["method"]
                paths[m].append(row["problem"])
                answers[m].append(int(row["accepted_mask_hex"], 16))
    order = paths[METHODS[0]]
    if len(order) != 1658 or order != sorted(set(order)) or any(p != order for p in paths.values()):
        raise ValueError("Missing, duplicate or unordered systems in serial results")
    return answers


def run(engine, method, reference):
    if engine == "Lean":
        command = ENGINES[engine]
    else:
        command = [OUT / "check-batch", engine.lower(), "+RTS", f"-N{WORKERS}",
                   "-A32m", "-qg", "-RTS"]
    mode = "plan" if method in ("extended", "target") else method
    lines = subprocess.check_output(
        command + [OUT / "systems.txt", OUT / f"{method}.txt", mode, str(GRAIN)],
        text=True, env={**os.environ, "LEAN_NUM_THREADS": str(WORKERS)}).splitlines()
    ns = int(lines[0])
    if ns <= 0 or len(lines) != len(reference) + 1:
        raise ValueError((engine, method, ns, len(lines)))
    for i, (actual, wanted) in enumerate(zip(lines[1:], reference)):
        if int(actual) != wanted:
            raise ValueError((engine, method, i, actual, wanted))
    return ns


def main():
    answers = expected()
    engines = list(ENGINES)
    samples = {(e, m): [] for e in engines for m in (*METHODS, "total")}
    for rnd in range(ROUNDS + 1):
        k = rnd % len(engines)
        totals = {}
        for engine in engines[k:] + engines[:k]:
            times = {m: run(engine, m, answers[m]) for m in METHODS}
            times["total"] = sum(times.values())
            totals[engine] = round(times["total"] / 1e6, 3)
            if rnd:
                for m, ns in times.items():
                    samples[engine, m].append(ns)
        print("batch round", rnd, totals, flush=True)
    with (OUT / "batch_rounds.csv").open("w") as raw, (OUT / "batch_timings.csv").open("w") as summary:
        rows, stats = csv.writer(raw), csv.writer(summary)
        rows.writerow(["engine", "method", "workers", "grain", "round", "ns"])
        stats.writerow(["method", "engine", "median_ms", "min_ms", "max_ms"])
        for (engine, m), values in samples.items():
            for rnd, ns in enumerate(values, 1):
                rows.writerow([engine, m, WORKERS, GRAIN, rnd, ns])
            stats.writerow([m, engine, *(f(values) / 1e6 for f in (statistics.median, min, max))])


if __name__ == "__main__":
    main()
