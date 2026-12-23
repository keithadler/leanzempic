"""Replay each generated decision through the exact Nat backend.

Untimed validation only. Never substitute these results for benchmark attempts.
"""
import csv
import hashlib
from pathlib import Path
import subprocess
import sys

d = Path('build/sat')
source = Path(sys.argv[1]) if len(sys.argv)>1 else d/'full.csv'
with source.open() as f:
    records = [r for r in csv.DictReader(f) if r['engine']=='Leanzempic']
assert len({r['instance'] for r in records}) == len(records) == 183
count=0
for row in records:
    if row['answer'] not in ('SAT','UNSAT'):
        continue
    path=d/row['instance']
    assert hashlib.sha256(path.read_bytes()).hexdigest()==row['sha256']
    result=subprocess.run([d/'cdcheck','exact',path],capture_output=True,check=True,timeout=30)
    assert result.stdout.decode().strip()==row['answer'],row
    count+=1
print('Exact arithmetic confirmed',count,'generated verdicts')
