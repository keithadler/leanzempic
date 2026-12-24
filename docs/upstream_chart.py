"""Render all upstream timing samples with the same log time axis for both backends."""
import json
from math import log10
from pathlib import Path
from statistics import median

here = Path(__file__).resolve().parent
data = json.loads((here.parent / "bench/realworld/measurements-4.36.json").read_text())
labels = dict(binarytrees="Binary trees", const_fold="Constant folding",
              deriv="Differentiation", qsort="Quicksort", rbmap="Red-black map",
              rbmap_checkpoint="Checkpointed map", unionfind="Union-find")
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1100" height="706" viewBox="0 0 1100 706">',
       '<title>Seven upstream Lean programs under heavy system load</title>',
       '<rect width="100%" height="100%" rx="16" fill="#0f172a"/>',
       '<g font-family="Arial, sans-serif" fill="#e2e8f0">']


def text(x, y, value, size=18, color="#e2e8f0", anchor="start", weight=400):
    svg.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" text-anchor="{anchor}" font-weight="{weight}">{value}</text>')


def pos(ms):
    assert 500 <= ms <= 100000
    return round(245 + 608 * log10(ms / 500) / log10(200), 2)


text(32, 45, "Seven programs from Lean’s benchmark suite", 30, weight=700)
text(32, 80, "Provisional timings under heavy system load. All seven answers matched.", 20, "#fbbf24")
colors = ["#93c5fd", "#2dd4bf"]
text(32, 121, "●  Native Lean", 19, colors[0])
text(210, 121, "●  Leanzempic", 19, colors[1])
text(422, 121, "Three runs per backend  ·  Wall time in seconds  ·  Log scale", 17)
for tick in (0.5, 1, 2, 5, 10, 20, 50, 100):
    x = pos(tick * 1000)
    text(x, 164, tick, 16, "#cbd5e1", "middle")
    svg.append(f'<path d="M{x} 176V631" stroke="#334155"/>')
text(1064, 164, "Median (s)", 17, anchor="end")
assert set(labels) == set(data["results"])
for i, (name, label) in enumerate(labels.items()):
    y = 208 + i * 65
    text(32, y+6, label)
    for j, engine in enumerate(("native", "generated")):
        values = [r[engine] for r in data["results"][name]["samples_ms"]]
        assert len(values) == 3 and median(values) == data["results"][name]["median_ms"][engine]
        cy = y + 12 * (2*j-1)
        color = colors[j]
        svg.append(f'<path d="M{pos(min(values))} {cy}H{pos(max(values))}" stroke="{color}" stroke-width="2"/>')
        for v in values:
            svg.append(f'<circle cx="{pos(v)}" cy="{cy}" r="5" fill="{color}" stroke="#0f172a"/>')
        text(1064, cy+6, f"{median(values)/1000:.3f}", 18, color, "end")
    svg.append(f'<path d="M32 {y+32}H1068" stroke="#25344a"/>')
text(32, 675, "Lean 4.36.0   /   GHC 9.14.1   /   macOS arm64     ·     One warm-up per backend, compilation excluded", 17, "#cbd5e1")
svg.append("</g></svg>")
(here / "upstream.svg").write_text("\n".join(svg) + "\n")
