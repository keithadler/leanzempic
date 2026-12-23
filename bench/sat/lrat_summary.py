"""Summarize paired proof checks, excluding incomplete triples from timing."""
import csv
from collections import Counter
from pathlib import Path
from statistics import median
import sys

base = Path(__file__).parent
args = sys.argv[1:]
graph = args and args[0] == "--graph"
if graph:
    args.pop(0)
inputs, times = args or (base / "lrat_inputs.csv", base / "lrat_times.csv")
with open(inputs) as src:
    manifest = list(csv.DictReader(src))
assert len(manifest) == len({r["instance"] for r in manifest}) == 183
proofs = {r["instance"]: int(r["bytes"]) for r in manifest if r["answer"] == "UNSAT"}
print(Counter(r["answer"] for r in manifest), sum(proofs.values()), "bytes")
with (base / "full.csv").open() as src:
    solved = {r["instance"]: r["answer"] for r in csv.DictReader(src)
              if r["engine"] == "Leanzempic"}
assert not any(solved[n] == "SAT" for n in proofs)
print("Original solver on proof set", Counter(solved[n] for n in proofs))
engines = ["Leanzempic", "Tenet-1", "Tenet-default"]
results = {e: {} for e in engines}
with open(times) as src:
    for row in csv.DictReader(src):
        n, e = row["instance"], row["engine"]
        assert n in proofs and n not in results[e]
        results[e][n] = float(row["ms"]) if row["result"] == "verified" else None
assert all(r.keys() == proofs.keys() for r in results.values())
common = [n for n in proofs if all(r[n] is not None for r in results.values())]
print(len(common), "shared successes")
for e, r in results.items():
    print(e, sum(v is not None for v in r.values()), "verified, median ms, total s",
          round(median(r[n] for n in common), 2), round(sum(r[n] for n in common)/1000, 3))
    if e != engines[0]:
        print("Leanzempic wins", sum(results[engines[0]][n] < r[n] for n in common))
    for group in ([n for n in common if proofs[n] < 1000000],
                  [n for n in common if proofs[n] >= 1000000]):
        if group:
            print(len(group), round(median(r[n] for n in group), 2))

if graph:
    if not common or len(common) != len(proofs):
        raise ValueError("The chart requires all three checkers to verify every proof")
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 490" width="960" height="490">',
           '<title>Median proof-checking time by LRAT file size</title>',
           '<rect width="960" height="490" rx="14" fill="#101b2c"/>',
           '<g font-family="Helvetica,Arial,sans-serif" fill="#f1f5f9">']

    def label(x, y, text, size=17, color="#f1f5f9", weight="normal"):
        svg.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" '
                   f'font-weight="{weight}">{text}</text>')

    label(36, 46, "UNSAT proof checking · Median time per file", 26, weight="bold")
    label(36, 77, f"All three configurations verified all {len(common)} proofs  ·  "
          "Milliseconds, including startup and parsing  ·  Lower is faster", 16, "#bac9df")
    groups = [("Under 1 MB", [n for n in common if proofs[n] < 1000000]),
              ("1 MB or larger", [n for n in common if proofs[n] >= 1000000])]
    names = ["Leanzempic", "Tenet-SAT · 1 worker", "Tenet-SAT · default"]
    colors = ["#41d9bf", "#92b9ff", "#c2a8ff"]
    scale = 570 / max(median(r[n] for n in g) for _, g in groups if g for r in results.values())
    for i, (title, group) in enumerate(groups):
        y = 124 + 167*i
        label(36, y, f"{title}  ·  {len(group)} proofs", 19, weight="bold")
        if not group:
            continue
        for j, e in enumerate(engines):
            ms = median(results[e][n] for n in group)
            w, top = ms * scale, y + 16 + j*36
            label(36, top+17, names[j])
            svg.append(f'<rect x="235" y="{top}" width="{w:.2f}" height="21" rx="4" fill="{colors[j]}"/>')
            label(round(247+w), top+17, f"{ms:.2f} ms", 17, colors[j], "bold")
    label(36, 464, "SAT Competition 2002 industrial track  ·  CaDiCaL text LRAT  ·  One run per file  ·  1 MB = 1,000,000 bytes",
          16, "#bac9df")
    svg.append("</g></svg>")
    (base / "lrat.svg").write_text("\n".join(svg) + "\n")
