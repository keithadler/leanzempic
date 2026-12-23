"""One matched wave of four processes per instance, each with a 1s limit."""
import csv, hashlib, subprocess, time
from concurrent.futures import ThreadPoolExecutor
from run import d, commands as baseline
commands=baseline.copy()

commands.update(Lean=['.lake/build/bin/cdcl'],Leanzempic=[d/'cdcheck','generated'],
                Haskell=[d/'cdcheck','manual'])

def attempt(engine,path):
    start=time.perf_counter_ns()
    try:
        p=subprocess.run(commands[engine]+[path],capture_output=True,timeout=1)
    except subprocess.TimeoutExpired:
        return engine,'timeout',''
    ms=round((time.perf_counter_ns()-start)/1e6,3)
    codes = {10:'SATISFIABLE',20:'UNSATISFIABLE'} if engine=='MiniSat' else {0:'SAT'}
    answer=p.stdout.decode(errors='replace').strip().splitlines()
    if not answer or p.returncode not in codes or (answer[-1]!=codes[p.returncode] and
            not (engine!='MiniSat' and answer[-1] in ('UNSAT','UNKNOWN'))):
        print(engine,path,p.returncode,p.stderr[:200],flush=True)
        return engine,'error',ms
    return engine,answer[-1].replace('ISFIABLE',''),ms

if __name__=='__main__':
    warm=d/'warm.cnf'
    warm.write_text('p cnf 1 1\n1 0\n')
    for engine in commands:
        attempt(engine,warm)
        assert attempt(engine,warm)[1]=='SAT'
    rows=list(csv.reader(open(d/'manifest.csv')))
    assert len(rows)==183 and len(set(r[0] for r in rows))==183
    with ThreadPoolExecutor(4) as pool, open(d/'full.csv','w') as out:
        w=csv.writer(out,lineterminator='\n')
        w.writerow(['instance','vars','clauses','sha256','engine','answer','ms'])
        for i,row in enumerate(sorted(rows,key=lambda r:int(r[2]))):
            path=d/row[0]
            assert hashlib.sha256(path.read_bytes()).hexdigest()==row[3]
            es=list(commands)
            jobs=[pool.submit(attempt,e,path) for e in es[i%4:]+es[:i%4]]
            results=[j.result() for j in jobs]
            for result in results:
                w.writerow(row+list(result))
            out.flush()
            print(i+1,row[0],results,flush=True)
            assert len({a for _,a,_ in results if a in ('SAT','UNSAT')})<=1
