"""Benchmark the archived TermCOMP standard string rewriting problems."""
import csv
import itertools
import statistics
import subprocess
import tempfile
import xml.etree.ElementTree as ET
from pathlib import Path

from run import ROOT, COMMANDS, execute

REV = "bf19a3c906ac76a49251779e41c3adf144caa16c"
DB = ROOT / "build/TPDB"
N = 4096


def parse(path, *, indexed=False):
    root = ET.parse(path)
    if root.findtext("strategy") != "FULL" or root.getroot().get("type") != "termination":
        raise ValueError(path)

    def side(node):
        symbols = []
        while len(node) == 1 and node[0].tag == "funapp":
            app = node[0]
            if [e.tag for e in app] != ["name", "arg"]:
                raise ValueError(path)
            symbols.append(app[0].text)
            node = app[1]
        if len(node) != 1 or node[0].tag != "var":
            raise ValueError(path)
        return symbols, node[0].text

    raw = []
    alphabet = set()
    for rule in root.find("trs/rules"):
        if rule.tag != "rule" or [e.tag for e in rule] != ["lhs", "rhs"]:
            raise ValueError(path)
        l, x = side(rule[0])
        r, y = side(rule[1])
        if x != y:
            raise ValueError(path)
        alphabet.update(l + r)
        raw.append((l, r))
    if indexed:
        ids = {name: i for i, name in enumerate(sorted(alphabet))}
        return [(tuple(ids[c] for c in l), tuple(ids[c] for c in r)) for l, r in raw]
    if len(alphabet) > 3:
        return None
    table = dict(zip(sorted(alphabet), "abc"))
    return [tuple(''.join(table[c] for c in w) for w in pair) for pair in raw]


def count_valid(rules):
    # A failed candidate is not evidence of nontermination.
    diffs = [tuple(l.count(c) - r.count(c) for c in "abc") for l, r in rules]
    return sum(all(x*a + y*b + z*c > 0 for a, b, c in diffs)
               for x, y, z in itertools.product(range(1, 17), repeat=3))


def main():
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=DB, text=True).strip()
    if rev != REV:
        raise ValueError("Wrong TPDB revision")
    files = sorted((DB / "SRS_Standard").rglob("*.xml"))
    names, batch, accepted = [], [], []
    for path in files:
        rules = parse(path)
        if rules is None:
            continue
        count = count_valid(rules)
        case = ((1, 1, 1), N, rules)
        names.append(str(path.relative_to(DB)))
        batch.append(case)
        accepted.append(count)
    if (len(files), len(batch)) != (1658, 1084):
        raise ValueError("Unexpected corpus size")
    print(len(files), "files,", len(batch), "supported,", sum(map(bool, accepted)), "certified", sum(accepted), "valid candidates", flush=True)
    samples = []
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "systems.txt"
        for i in range(8):
            order = list(COMMANDS)
            k = i % len(order)
            times = execute(path, batch, order[k:] + order[:k], accepted)
            if i:
                samples.append(times)
    with (ROOT / "build/termination/tpdb.csv").open("w") as f:
        writer = csv.writer(f)
        writer.writerow(["problem", "rules", "valid_candidates", "base_weights", "round", *COMMANDS])
        for i, (name, case) in enumerate(zip(names, batch)):
            for j, sample in enumerate(samples):
                writer.writerow([name, len(case[2]), accepted[i], case[0], j+1,
                                 *(sample[m][i] for m in COMMANDS)])
    for group in (None, True, False):
        indices = [i for i, ok in enumerate(accepted) if group is None or bool(ok) == group]
        print("certified =", group, len(indices), "systems", len(indices)*N, "checks")
        for mode in COMMANDS:
            totals = [sum(s[mode][i] for i in indices) for s in samples]
            print(mode, *(round(v, 2) for v in (statistics.median(totals), min(totals), max(totals))))


if __name__ == "__main__":
    main()
