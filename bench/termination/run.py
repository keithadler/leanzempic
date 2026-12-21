"""Run after build.sh. All three executables consume the same text fixtures."""
import itertools
import random
import statistics
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
COMMANDS = {
    "Lean": [".lake/build/bin/termination"],
    "Generated": ["build/termination/check", "generated"],
    "Manual": ["build/termination/check", "manual"],
}


def expected(weights, n, rules):
    # Each strict inequality cuts the integer interval of valid offsets.
    lo, hi = 0, n - 1
    for left, right in rules:
        diff = sum(w * (left.count(c) - right.count(c))
                   for c, w in zip("abc", weights))
        slope = len(left) - len(right)
        if slope > 0:
            lo = max(lo, (-diff) // slope + 1)
        elif slope < 0:
            hi = min(hi, (diff - 1) // -slope)
        elif diff <= 0:
            return 0
    return max(0, hi - lo + 1)


def execute(path, cases, order, grid_counts=None):
    answers = []
    with path.open("w") as f:
        for weights, n, rules in cases:
            print(*weights, n, *(l + ">" + r for l, r in rules), file=f)
            if grid_counts is None:
                answers.append(expected(weights, n, rules))
    if grid_counts is not None:
        answers = grid_counts
    times = {}
    for name in order:
        out = subprocess.check_output(COMMANDS[name] + [path] + ([] if grid_counts is None else ["grid"]), cwd=ROOT, text=True)
        rows = [tuple(map(int, line.split())) for line in out.splitlines()]
        if len(rows) != len(answers):
            raise ValueError(f"{name}: wrong number of results")
        for i, (got, ns) in enumerate(rows):
            if got != answers[i]:
                raise ValueError(f"{name}: case {i}, {got} != {answers[i]}: {cases[i]}")
        times[name] = [ns / 1e6 for _, ns in rows]
    return times


def main(path):
    rng = random.Random(408)
    def word(n):
        return ''.join(rng.choices("abc", k=n))

    words = ["", "a", "b", "c", "ab", "cc"]
    cases = [(w, 1, [(l, r)]) for w in itertools.product(range(4), repeat=3)
             for l in words for r in words]
    for _ in range(1000):
        w = tuple(rng.choice([0, 1, 7, 2**64-1, 2**100]) for _ in range(3))
        rules = [(word(rng.randrange(12)), word(rng.randrange(12)))
                 for _ in range(rng.randrange(9))]
        cases.append((w, rng.randrange(20), rules))
    execute(path, cases, COMMANDS)
    print(f"{len(cases)} cases matched the independent arithmetic oracle", flush=True)

    # Equal-length sides cancel the common offset. The last rule can switch
    # from success to failure halfway through the sweep.
    suffixes = [word(7) for _ in range(64)]
    # Use permutations to preserve the suffix weight exactly.
    rules = [("a" + s, "b" + s[::-1]) for s in suffixes]
    workloads = {
        "all pass": ((50002, 1, 3), 50000, rules),
        "mixed last": ((25002, 1, 3), 50000, rules[:-1] + [("a", "bb")]),
        "reject first": ((1, 2, 3), 3000000, rules),
        "large naturals": ((2**100, 1, 3), 2500, rules),
    }
    batch = list(workloads.values())
    samples = []
    for i in range(8):
        order = list(COMMANDS)
        offset = i % len(order)
        times = execute(path, batch, order[offset:] + order[:offset])
        if i:
            samples.append(times)
    print("Median ms [min, max] over 7 runs after warmup")
    for j, (label, case) in enumerate(workloads.items()):
        print(label, expected(*case), "/", case[1])
        for name in COMMANDS:
            ts = [s[name][j] for s in samples]
            print(f"  {name}: {statistics.median(ts):.2f} [{min(ts):.2f}, {max(ts):.2f}]")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp) / "systems.txt")
