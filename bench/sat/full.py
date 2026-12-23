"""One matched wave of six processes per instance, each with a 1s limit."""
import csv, hashlib, subprocess, time
from concurrent.futures import ThreadPoolExecutor
from run import d, commands as baseline
commands=baseline.copy()

commands.update(Lean=['.lake/build/bin/cdcl'],Leanzempic=[d/'cdcheck','generated'],
                Haskell=[d/'cdcheck','manual'])

external={'CaDiCaL':['cadical','-q','-n'], 'Kissat':['kissat','-q','-n']}
commands.update(external)

def attempt(engine,path):
    start=time.perf_counter_ns()
    try:
        p=subprocess.run(commands[engine]+[path],capture_output=True,timeout=1)
    except subprocess.TimeoutExpired:
        return engine,'timeout',''
    ms=round((time.perf_counter_ns()-start)/1e6,3)
    lines=p.stdout.decode(errors='replace').strip().splitlines()
    if engine in external or engine=='MiniSat':
        prefix='s ' if engine in external else ''
        answer={10:'SAT',20:'UNSAT'}.get(p.returncode)
        if answer and lines==[prefix+answer+'ISFIABLE']:
            return engine,answer,ms
    elif p.returncode==0 and len(lines)==1 and lines[0] in ('SAT','UNSAT','UNKNOWN'):
        return engine,lines[0],ms
    print(engine,path,p.returncode,lines[:2],p.stderr[:200],flush=True)
    return engine,'error',ms

if __name__=='__main__':
    for name,cmd in external.items():
        version=subprocess.check_output([cmd[0],'--version'],text=True).strip()
        print(name,version,flush=True)
    warm=d/'warm.cnf'
    warm.write_text('p cnf 1 1\n1 0\n')
    for engine in commands:
        attempt(engine,warm)
        assert attempt(engine,warm)[1]=='SAT'
    rows=list(csv.reader(open(d/'manifest.csv')))
    assert len(rows)==183 and len(set(r[0] for r in rows))==183
    with ThreadPoolExecutor(len(commands)) as pool, open(d/'full.csv','w') as out:
        w=csv.writer(out,lineterminator='\n')
        w.writerow(['instance','vars','clauses','sha256','engine','answer','ms'])
        for i,row in enumerate(sorted(rows,key=lambda r:int(r[2]))):
            path=d/row[0]
            assert hashlib.sha256(path.read_bytes()).hexdigest()==row[3]
            es=list(commands)
            jobs=[pool.submit(attempt,e,path) for e in es[i%len(es):]+es[:i%len(es)]]
            results=[j.result() for j in jobs]
            for result in results:
                w.writerow(row+list(result))
            out.flush()
            print(i+1,row[0],results,flush=True)
            assert len({a for _,a,_ in results if a in ('SAT','UNSAT')})<=1
