"""Render the README graphic from the checked benchmark summaries."""
import csv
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
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1440" height="540" font-family="Helvetica Neue,Arial,sans-serif">',
       '<rect width="1440" height="540" fill="#0f172a"/>']
white, muted, teal, blue = '#f1f5f9','#afbed3','#2dd4bf','#91baff'


def label(x,y,s,size=25,color=white,weight=400):
    svg.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" font-weight="{weight}">{s}</text>')


def bar(x,y,w,color):
    svg.append(f'<rect x="{x}" y="{y}" width="{w:.2f}" height="24" rx="5" fill="{color}"/>')


label(54,68,'Termination certificate checking',43,white,700)
label(54,112,f'{len(cov):,} TPDB string rewriting systems   /   Lean 4.36.0   /   GHC 9.14.1   /   Apple M3',25,muted)
label(54,188,'Median time • lower is faster',28,white,600)
label(865,188,'Certificate coverage',28,white,600)
for i,(key,name) in enumerate([('Generated','Leanzempic'),('Lean','Native Lean'),('Manual','Handwritten Haskell')]):
    y=250+68*i
    label(54,y,name)
    bar(311,y-21,365*times[key]/max(times.values()),teal if i==0 else blue)
    label(697,y,f'{times[key]/1000:.3f} s',25,white,600)
for i,(name,group) in enumerate([('Wenzel_16',wenzel),('All families',cov)]):
    y=247+106*i
    total=sum(int(r['certified']) for r in group)
    added=sum(r['source']=='context' for r in group)
    label(865,y,name)
    label(1050,y,f'{total:,} / {len(group):,}',25,white,600)
    label(1275,y,f'+{added}',25,teal,600)
    bar(865,y+19,496,'#334155')
    bar(865,y+19,496*total/len(group),teal)
    bar(865,y+19,496*(total-added)/len(group),blue)
label(54,467,'Seven rounds after warmup. Timings exclude search, parsing and startup.',23,muted)
label(54,504,'Coverage includes termination and nontermination. Teal shows additional certificates from context-dependent substitutions.',23,muted)
svg.append('</svg>')
(here/'benchmark.svg').write_text('\n'.join(svg)+'\n')
run(['rsvg-convert','benchmark.svg','-o','benchmark.png'],cwd=here,check=True)
