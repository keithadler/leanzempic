"""Check the counting family one engine at a time, outside the full run."""
import csv
import hashlib
from full import commands, attempt, d

if __name__ == '__main__':
    with (d/'manifest.csv').open() as f:
        cases = sorted(row for row in csv.reader(f) if row[0].startswith('homer'))
    assert len(cases)==15
    warm=d/'warm.cnf'
    warm.write_text('p cnf 1 1\n1 0\n')
    for engine in commands:
        attempt(engine,warm)
        assert attempt(engine,warm)[1]=='SAT'
    with (d/'isolated.csv').open('w') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['instance','sha256','engine','answer','ms'])
        for i,(name,_,_,digest) in enumerate(cases):
            path=d/name
            assert hashlib.sha256(path.read_bytes()).hexdigest()==digest
            es=list(commands)
            for e in es[i%len(es):]+es[:i%len(es)]:
                result=attempt(e,path)
                out.writerow([name,digest,*result])
                assert result[1] in ('UNSAT','timeout'),(name,result)
            f.flush()
