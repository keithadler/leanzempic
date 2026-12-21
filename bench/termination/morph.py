"""Pull an affine interpretation back along short word substitutions."""
from itertools import product
from automata import encode
import block


def transforms(line, depth):
    _,m,n,e,c,f=line.split()
    m,n=int(m),int(n)
    edges,costs,scales=[list(map(int,t.split(','))) for t in (e,c,f)]
    unit=tuple((i,0,1) for i in range(m))
    seen={unit}
    frontier=[unit]
    for _ in range(depth):
        more=[]
        for v,a in product(frontier,range(n)):
            u=tuple((edges[q*n+a],x+p*costs[q*n+a],p*(1+scales[q*n+a])) for q,x,p in v)
            if u not in seen:
                seen.add(u)
                more.append(u)
        frontier=more
    return sorted(seen)


def transfer(systems,seeds,out,binary=6,ternary=4):
    """Try each short substitution in either direction, checking integer tables."""
    import subprocess
    result={}
    for line in sorted(set(seeds)):
        if not line.startswith(('U ','V ')):
            continue
        for k,depth in ((2,binary),(3,ternary)):
            ids=[i for i,rs in systems.items() if i not in result and max(sum(rs[0],()))==k-1]
            if not ids:
                continue
            ts=transforms(line,depth)
            m=len(ts[0])
            data=[f'{m} {len(ts)} {len(ids)}']
            data.extend(f'{q} {x} {p}' for letter in ts for q,x,p in letter)
            for i in ids:
                data.append(' '.join(''.join(map(str,w)) for w in systems[i][0]))
            rows=subprocess.check_output([out/'substitute'],input='\n'.join(data)+'\n',text=True)
            for i,row in zip(ids,rows.splitlines(),strict=True):
                if row=='-':
                    continue
                d,*indices=row.split()
                letters=[ts[int(j)] for j in indices[:k]]
                edges=[a[q] for q in range(m) for a in letters]
                e,c,f=zip(*edges)
                candidate=f'{d} {m} {k} {encode(e)} {encode(c)} {encode(x-1 for x in f)}'
                if block.verify(systems[i],candidate):
                    result[i]=candidate
    return result


def refine(out,systems,methods,proposals):
    """Search the remaining single-rule systems, preserving all previous hits."""
    import subprocess
    inputs=''.join(','.join(map(str,l))+'>'+','.join(map(str,r))+'\n'
                   for rs in systems.values() for l,r in rs)
    seeds=[]
    for mode in ('small','wide'):
        rows=subprocess.check_output([out/'affine',mode],input=inputs,text=True).splitlines()
        for rs,line in zip(systems.values(),rows,strict=True):
            if line!='-':
                if not block.verify(rs,line):
                    raise ValueError('invalid annealing proposal')
                seeds.append(line)
    for i,cert in transfer(systems,seeds,out,binary=5,ternary=3).items():
        methods[i]='transfer'
        proposals[i]=cert
    import contextual
    contextual.refine(out, systems, seeds, methods, proposals)
