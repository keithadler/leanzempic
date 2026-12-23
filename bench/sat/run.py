import csv, hashlib, lzma, subprocess, time, zipfile
from pathlib import Path

d = Path('build/sat')
archive = d/'data.zip'
assert hashlib.md5(archive.read_bytes()).hexdigest() == '87c2dadb2396b1dd70ef81b437c40532'
commands = {'Lean':['.lake/build/bin/satbench'], 'Leanzempic':[d/'check','generated'],
            'Haskell':[d/'check','manual'], 'MiniSat':[d/'mini','-verb=0']}

def run(engine,path):
    start = time.perf_counter_ns()
    try:
        p = subprocess.run(commands[engine]+[path], capture_output=True, timeout=1)
    except subprocess.TimeoutExpired:
        return 'timeout', ''
    elapsed = (time.perf_counter_ns()-start)/1e6
    answer = p.stdout.decode().strip().splitlines()[-1]
    if engine == 'MiniSat':
        assert (p.returncode,answer) in [(10,'SATISFIABLE'),(20,'UNSATISFIABLE')]
        answer = answer.replace('ISFIABLE','')
    else:
        assert p.returncode == 0 and answer in ('SAT','UNSAT'), p
    return answer, round(elapsed,3)

def prepare(data,path):
    lines = [l.strip() for l in data.decode('latin1').splitlines() if l.strip() and not l.strip().startswith('c')]
    p,cnf,n,m = lines[0].split()
    assert (p,cnf)==('p','cnf')
    n,m = int(n),int(m)
    nums = [int(x) for line in lines[1:] for x in line.split()]
    assert nums.count(0)==m and (not nums or nums[-1]==0) and all(abs(i)<=n for i in nums)
    path.write_text(f'p cnf {n} {m}\n'+''.join(f'{i} ' if i else '0\n' for i in nums))
    return n,m

if __name__ == '__main__':
    warm = d/"warm.cnf"
    warm.write_text("p cnf 1 1\n1 0\n")
    for engine in commands:
        run(engine,warm)
        assert run(engine,warm)[0]=="SAT"
    with zipfile.ZipFile(archive) as z, open(d/'results.csv','w') as out:
        sizes = []
        for name in z.namelist():
            if name.endswith('.xz'):
                with lzma.LZMAFile(z.open(name)) as f:
                    sizes.append((int(next(l for l in f if l.startswith(b'p ')).split()[3]),name))
        assert len(sizes)==183
        w = csv.writer(out,lineterminator='\n')
        w.writerow(['instance','vars','clauses','round','engine','answer','ms'])
        for m,name in sorted(sizes)[:12]:
            path = d/name[:-3]
            n,count = prepare(lzma.decompress(z.read(name)),path)
            assert count==m
            answers = set()
            for r in range(4):
                engines = list(commands)
                for e in engines[r:]+engines[:r]:
                    a,t = run(e,path)
                    if a!='timeout': answers.add(a)
                    assert len(answers)<=1,(name,e,answers)
                    w.writerow([name,n,m,r+1,e,a,t])
                out.flush()
            print(name,answers,flush=True)
