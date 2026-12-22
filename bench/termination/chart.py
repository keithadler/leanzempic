"""Render the README graphic from the checked benchmark summaries."""
import csv
import statistics
from pathlib import Path
from subprocess import run

here = Path(__file__).resolve().parent
out = here.parents[1] / 'build/termination/full'


def rows(file):
    with (out / file).open() as f:
        return list(csv.DictReader(f))


cov = rows('coverage.csv')
times = {r['engine']: float(r['median_ms']) for r in rows('timings.csv') if r['method']=='total'}
wenzel = [r for r in cov if '/Wenzel_16/' in r['problem']]
scale = 440 / max(times.values())
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1440" height="650" font-family="Helvetica Neue,Arial,sans-serif">',
       '<rect width="1440" height="650" fill="#0f172a"/>']
white, muted, teal, blue = '#f1f5f9','#afbed3','#2dd4bf','#91baff'


def label(x,y,s,size=25,color=white,weight=400):
    svg.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" font-weight="{weight}">{s}</text>')


def bar(x,y,w,color):
    svg.append(f'<rect x="{x}" y="{y}" width="{w:.2f}" height="19" rx="4" fill="{color}"/>')


label(54,69,'Serial termination certificate checking',43,white,700)
label(54,111,f'{len(cov):,} TPDB string rewriting systems   /   Lean 4.36.0   /   GHC 9.14.1   /   Apple M3',25,muted)
label(54,178,'Median checking time',27,white,600)
label(955,178,'Certificate coverage',27,white,600)
for i,(key,name) in enumerate([('Generated','Leanzempic'),('Lean','Native Lean'),('Manual','Handwritten Haskell')]):
    y=231+107*i
    label(54,y+31,name)
    w=times[key]*scale
    color=teal if key=='Generated' else blue
    bar(310,y+13,w,color)
    label(324+w,y+31,f'{times[key]:,.2f} ms',22,color,600)
for i,(name,group) in enumerate([('Wenzel_16',wenzel),('All families',cov)]):
    y=256+138*i
    total=sum(int(r['certified']) for r in group)
    label(955,y,name)
    label(1173,y,f'{total:,} / {len(group):,}',25,white,600)
    bar(955,y+22,422,'#334155')
    bar(955,y+22,422*total/len(group),teal)
    label(955,y+75,f'{100*total/len(group):.2f}% certified',22,muted)
if (out / 'table_comparison.csv').exists():
    pairs = rows('table_comparison.csv')
    def median(key):
        return statistics.median(sum(int(r[key]) for r in pairs if int(r['round']) == j)
                                 for j in range(1, 8)) / 1e6
    label(54,566,f"Separate paired run   /   Leanzempic with packing off: {median('plain_ns'):.2f} ms    •    packing on: {median('packed_ns'):.2f} ms",23,teal)
else:
    label(54,566,'One thread per engine. Each round sums checking time across all 1,658 systems and eight workloads.',23,muted)
label(54,605,'Median of seven rounds after warmup. Timings exclude search, parsing and startup.',23,muted)
svg.append('</svg>')
(here/'benchmark.svg').write_text('\n'.join(svg)+'\n')
run(['rsvg-convert','benchmark.svg','-o','benchmark.png'],cwd=here,check=True)
