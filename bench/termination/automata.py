"""Untrusted synthesis of finite-state interpretations, plus exact validation."""
from collections import Counter
from itertools import product
from math import lcm
import z3


def encode(row):
    return ",".join(map(str,row))


def integer_values(s, xs):
    if s.check()!=z3.sat:
        return None
    model=s.model()
    vals=[model.eval(x,model_completion=True).as_fraction() for x in xs]
    scale=lcm(*(v.denominator for v in vals))
    return [int(v*scale) for v in vals]


def build(rs, n, b, edges, cost, rev):
    # Prefix automata synchronize after a bounded number of letters. Compute
    # all continuation bounds by exact dynamic programming, independent of Z3.
    m=len(edges)//n
    gaps=[0]*(m*m)
    for _ in range(m+1):
        new=[max([0]+[cost[j*n+a]-cost[i*n+a]+b*gaps[edges[i*n+a]*m+edges[j*n+a]]
                      for a in range(n)]) for i in range(m) for j in range(m)]
        if new==gaps:
            break
        gaps=new
    else:
        return None
    if not check(rs,m,n,b,edges,cost,gaps):
        return None
    return " ".join(["T" if rev else "S",str(m),str(n),str(b),encode(edges),encode(cost),encode(gaps)])


def check(rs,m,n,b,edges,cost,gaps):
    if min(m,n,b)<1 or len(edges)!=m*n or len(cost)!=m*n or len(gaps)!=m*m:
        return False
    if min(edges+cost+gaps)<0 or max(edges)>=m:
        return False
    for i,j,a in product(range(m),range(m),range(n)):
        x,y=i*n+a,j*n+a
        if gaps[i*m+j]+cost[x]<cost[y]+b*gaps[edges[x]*m+edges[y]]:
            return False
    def run(q,w):
        v,p=0,1
        for a in w:
            x=q*n+a%n
            v+=p*cost[x]
            q=edges[x]
            p*=b
        return v,p,q
    for l,r in rs:
        for q in range(m):
            u,p,i=run(q,l)
            v,t,j=run(q,r)
            if p<t or u<=v+t*gaps[i*m+j]:
                return False
    return True


def verify(rs,line):
    tag,m,n,b,edges,cost,gaps=line.split()
    if tag=="T":
        rs=[(l[::-1],r[::-1]) for l,r in rs]
    return tag in ("S","T") and check(rs,int(m),int(n),int(b),
        *[list(map(int,x.split(","))) for x in (edges,cost,gaps)])


def windows(rs,k,b,n,rev):
    # Index states by the last k symbols. Once k symbols have been read,
    # earlier context cannot affect the state. Bound each boundary separately.
    m=n**k
    x=z3.RealVector("window",m*n)
    def term(w):
        a=Counter()
        h=0
        for i,c in enumerate(w):
            h=(h*n+c)%(m*n)
            if i>=k:
                a[h]+=b**(i-k)
        return a
    def diff(l,r):
        d=term(l)
        d.subtract(term(r))
        return sum(v*x[i] for i,v in d.items() if v)
    s=z3.SolverFor("QF_LRA")
    s.set(rlimit=400000)
    s.add([v>=0 for v in x])
    for i,(l,r) in enumerate(rs):
        if min(len(l),len(r))<k or (b!=1 and len(l)!=len(r)):
            return None
        a,c=z3.Reals(f"a{i} c{i}")
        s.add(a+c+b**k*diff(l,r)>=1,c<=0)
        for p in product(range(n),repeat=k):
            s.add(a<=diff(p+l[:k],p+r[:k]))
        for h in range(1,k+1):
            for p in product(range(n),repeat=h):
                s.add(c<=b**len(l)*diff(l[-k:]+p,r[-k:]+p))
    costs=integer_values(s,x)
    if costs:
        return build(rs,n,b,[i%m for i in range(m*n)],costs,rev)


def prefixes(rs,n,b,rev,memory=0,*,factors=False):
    states=sorted({()}|{l[:i] for l,r in rs for i in range(len(l))})
    if factors:
        # Track the longest suffix occurring anywhere on either side.
        states=sorted({()} | {w[j:i] for pair in rs for w in pair
                              for i in range(1,len(w)+1) for j in range(i)})
    elif memory:
        states=list(product(range(n),repeat=memory))
    if len(states)>(240 if factors else 150 if memory else 30):
        return None
    ids={p:i for i,p in enumerate(states)}
    def nxt(p,a):
        w=p+(a,)
        return next(ids[w[i:]] for i in range(len(w)+1) if w[i:] in ids)
    edges=[nxt(p,a) for p in states for a in range(n)]
    def path(i,w):
        it=Counter()
        for k,a in enumerate(w):
            it[i*n+a]+=b**k
            i=edges[i*n+a]
        return it,i
    cost=z3.RealVector("prefix",len(states)*n)
    s=z3.SolverFor("QF_LRA")
    s.set(rlimit=2000000 if factors else 1200000 if memory else 250000)
    s.add([c>=0 for c in cost])
    g={}
    def gap(i,j):
        if i==j:
            return 0
        if (i,j) not in g:
            g[i,j]=z3.Real(f"g{i}_{j}")
        return g[i,j]
    for l,r in rs:
        if len(l)<len(r) and b>1:
            return None
        for i in range(len(states)):
            x,u=path(i,l)
            y,v=path(i,r)
            x.subtract(y)
            s.add(sum(d*cost[h] for h,d in x.items() if d)>=1+b**len(r)*gap(u,v))
    done=set()
    while set(g)-done:
        if len(g)>(3000 if factors else 500):
            return None
        for i,j in sorted(set(g)-done):
            s.add(g[i,j]>=0)
            for a in range(n):
                s.add(g[i,j]+cost[i*n+a]>=cost[j*n+a]+b*gap(edges[i*n+a],edges[j*n+a]))
            done.add((i,j))
    vals=integer_values(s,cost)
    if vals:
        return build(rs,n,b,edges,vals,rev)


def solve(rs):
    n=1+max(x for pair in rs for w in pair for x in w)
    if len(rs)>12 or n>12:
        return None
    both=[rs,[(l[::-1],r[::-1]) for l,r in rs]]
    bases=(1,2,4,16) if all(len(l)>=len(r) for l,r in rs) else (1,)
    for k in range(1,6):
        if n**k>32 or any(min(len(l),len(r))<k for l,r in rs):
            break
        for b,rev in product(bases,range(2)):
            p=windows(both[rev],k,b,n,rev)
            if p:
                return p
    for b,rev in product(bases[:2],range(2)):
        p=prefixes(both[rev],n,b,rev)
        if p:
            return p
