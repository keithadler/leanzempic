"""Check the full result matrix and report comparable end-to-end measurements."""
import csv
from collections import Counter, defaultdict
from statistics import median
from pathlib import Path
import sys

rows = defaultdict(dict)
identity = {}
engines = ['Lean','Leanzempic','Haskell','MiniSat','CaDiCaL','Kissat']
decided = {'SAT','UNSAT'}
with Path(sys.argv[1] if len(sys.argv)>1 else 'build/sat/full.csv').open() as f:
    for r in csv.DictReader(f):
        name,e = r['instance'],r['engine']
        info = r['vars'],r['clauses'],r['sha256']
        assert identity.setdefault(name,info)==info
        assert e in engines and e not in rows[name]
        assert r['answer'] in decided | {'timeout','UNKNOWN','error'}
        rows[name][e]=r
assert len(rows)==183
common=[]
for name,group in rows.items():
    assert set(group)==set(engines)
    answers=[r['answer'] for r in group.values() if r['answer'] in decided]
    assert len(set(answers))<=1,name
    if len(answers)==len(engines):
        common.append(group)
print('Shared solves:',len(common))
print('| Engine | SAT | UNSAT | Solved | Timeout | Unknown | Error | Shared median (ms) |')
print('|---|---:|---:|---:|---:|---:|---:|---:|')
for e in engines:
    c=Counter(g[e]['answer'] for g in rows.values())
    ms=median(float(g[e]['ms']) for g in common) if common else float('nan')
    print(f"| {e} | {c['SAT']} | {c['UNSAT']} | {c['SAT']+c['UNSAT']} | {c['timeout']} | {c['UNKNOWN']} | {c['error']} | {ms:.2f} |")
