"""Compare paired verdicts. Use --ten to compare the two ten-second runs."""
import csv
from pathlib import Path
from statistics import median
import sys

root = Path(__file__).parent
engines = ['Lean','Leanzempic','Haskell','MiniSat']

current=engines+['CaDiCaL','Kissat']

def read(path, expected):
    rows = {}
    with path.open() as f:
        for row in csv.DictReader(f):
            key = (row['instance'], row['engine'])
            assert key not in rows and key[1] in expected
            rows[key] = row
    assert len(rows)==183*len(expected)
    return rows

ten = sys.argv[1:2] == ['--ten']
if ten:
    sys.argv.pop(1)
    engines = current
old = read(root/('previous-10s.csv' if ten else 'counting.csv'),engines)
new = read(Path(sys.argv[1]) if len(sys.argv)>1 else root/('full-10s.csv' if ten else 'full.csv'),current)
names = sorted({n for n,_ in old})
assert len(names)==183 and old.keys() <= new.keys()
for n in names:
    records = [old[n,e] for e in engines]+[new[n,e] for e in current]
    assert len({(r['sha256'],r['vars'],r['clauses']) for r in records})==1,n
    assert len({r['answer'] for r in records if r['answer'] in ('SAT','UNSAT')})<=1,n

def solved(rows,e):
    return {n for n in names if rows[n,e]['answer'] in ('SAT','UNSAT')}

print('| Engine | Before | Now | Gained | Lost |')
print('|---|---:|---:|---:|---:|')
for e in engines:
    a,b=solved(old,e),solved(new,e)
    print(f'| {e} | {len(a)} | {len(b)} | {len(b-a)} | {len(a-b)} |')
common=set.intersection(*(solved(r,e) for r in (old,new) for e in engines))
print(f'\nThe {len(engines)} returning engines finished {len(common)} instances in both runs.')
for e in engines:
    for label,items in [('gained',solved(new,e)-solved(old,e)),('lost',solved(old,e)-solved(new,e))]:
        print(e,label,', '.join(n.split('.')[0] for n in sorted(items)) or 'none')
    if common:
        print(e,'matched medians (ms)',*[round(median(float(r[n,e]['ms']) for n in common),2) for r in (old,new)])

if len(sys.argv)>2:
    # A common zero-to-183 scale keeps the timeout gap visible.
    limit = "Ten seconds" if ten else "One second"
    prev = "Previous run (six engines)" if ten else "Previous run (four engines)"
    note = "Both runs use a ten-second limit" if ten else "First measurements for CaDiCaL and Kissat"
    parts=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 520" width="960" height="520">',
           '<title>SAT Competition 2002 industrial instances solved before and after the search changes</title>',
           '<rect width="960" height="520" rx="14" fill="#101b2c"/>',
           '<g font-family="Helvetica,Arial,sans-serif" fill="#f1f5f9">',
           '<text x="36" y="46" font-size="26" font-weight="bold">SAT Competition 2002 · Industrial track</text>',
           f'<text x="36" y="77" font-size="17" fill="#bac9df">183 instances · {limit} per solver · Six concurrent processes</text>',
           '<rect x="228" y="103" width="14" height="14" fill="#92b9ff"/>',
           '<text x="252" y="116" font-size="16">Current run</text>',
           '<path d="M408 102v17" stroke="white" stroke-width="3"/>',
           f'<text x="422" y="116" font-size="16">{prev}</text>',
           '<text x="835" y="116" font-size="16">Solved</text>']
    for i,e in enumerate(sorted(current,key=lambda e:-len(solved(new,e)))):
        y=143+i*52
        label={'Lean':'Native Lean','Haskell':'Handwritten Haskell'}.get(e,e)
        a,b=(len(solved(old,e)) if e in engines else 0),len(solved(new,e))
        color="#36d4bf" if e=="Leanzempic" else "#92b9ff"
        parts.extend([f'<text x="36" y="{y+19}" font-size="18">{label}</text>',
                      f'<rect x="228" y="{y}" width="549" height="25" rx="4" fill="#283954"/>',
                      f'<rect x="228" y="{y}" width="{3*b}" height="25" rx="4" fill="{color}"/>',
                      f'<path d="M{228+3*a} {y-4}v33" stroke="white" stroke-width="3"/>' if e in engines else "",
                      f'<text x="835" y="{y+19}" font-size="18">{b} / 183</text>'])
    parts.extend([f'<text x="36" y="488" font-size="16" fill="#bac9df">End-to-end wall time including parsing · {note}</text>',
                  '</g></svg>'])
    Path(sys.argv[2]).write_text('\n'.join(parts)+'\n')
