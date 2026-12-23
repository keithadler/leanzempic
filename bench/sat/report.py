import csv
from statistics import median
from run import commands,d

rows = list(csv.DictReader(open(d/'results.csv')))
assert len(rows)==192
common = []
print('| Instance | Result | '+' | '.join(commands)+' |')
print('|---|---|---:|---:|---:|---:|')
for name in dict.fromkeys(r['instance'] for r in rows):
    runs = [r for r in rows if r['instance']==name]
    verdict, = set(r['answer'] for r in runs)-{'timeout'}
    cells = []
    for engine in commands:
        times = [float(r['ms']) for r in runs if r['engine']==engine and r['ms']]
        cells.append(f'{median(times):.2f}' if len(times)==4 else f'{4-len(times)} timeout(s)')
    if all(r['ms'] for r in runs):
        common.extend(runs)
    print('| '+' | '.join([name.split('.')[0],verdict]+cells)+' |')
print()
for e in commands:
    t = [float(r['ms']) for r in common if r['engine']==e]
    print(e, len(t), median(t), sum(r['engine']==e and not r['ms'] for r in rows))
