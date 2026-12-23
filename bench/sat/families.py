"""Group the measured solves by the archive's filename prefixes, after timing."""
import csv
from collections import defaultdict
from pathlib import Path
import re
import sys

engines = ['Lean', 'Leanzempic', 'Haskell', 'MiniSat', 'CaDiCaL', 'Kissat']
groups = defaultdict(lambda: defaultdict(dict))
path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('full.csv')
with path.open() as f:
    for r in csv.DictReader(f):
        name = r['instance']
        family = re.match('[a-z_]+',name)[0].rstrip('_')
        if name.startswith("f2clk_"):
            family = "f2clk"
        if name.startswith('fpga_routing-'):
            family = 'fpga_routing'
        row = groups[family][name]
        assert r['engine'] in engines and r['engine'] not in row
        row[r['engine']] = r['answer']
assert sum(map(len,groups.values())) == 183
print('| Family | Inputs | ' + ' | '.join(engines) + ' |')
print('|---|' + '---:|'*(1+len(engines)))
for family, rows in sorted(groups.items()):
    counts = [sum(r[e] in ('SAT','UNSAT') for r in rows.values()) for e in engines]
    print(f'| `{family}` | {len(rows)} | ' + ' | '.join(map(str,counts)) + ' |')
