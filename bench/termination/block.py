"""Search for synchronized affine automata. A pattern hit scales later visits."""
from itertools import product
from automata import encode


def verify(rs,line):
    flag,m,n,e,c,f=line.split()
    m,n=int(m),int(n)
    edges,cost,factor=[list(map(int,x.split(','))) for x in (e,c,f)]
    if flag not in ("U","V") or min(m,n)<1 or any(len(x)!=m*n for x in (edges,cost,factor)):
        return False
    if min(edges+cost+factor)<0 or max(edges)>=m:
        return False
    def run(q,w):
        v,p=0,1
        for a in reversed(w) if flag=="V" else w:
            k=q*n+a%n
            v+=p*cost[k]
            p*=1+factor[k]
            q=edges[k]
        return q,v,p
    for l,r in rs:
        for q in range(m):
            i,x,p=run(q,l)
            j,y,t=run(q,r)
            if i!=j or p<t or x<=y:
                return False
    return True


def solve(rs):
    """Try other reset states and solve nonnegative edge costs exactly."""
    if not rs or len(rs)>12 or max(len(w) for pair in rs for w in pair)>16:
        return None
    if any(not l for l,r in rs):
        return None
    n=1+max(a for pair in rs for w in pair for a in w)
    for rev in (True,False):
        rules=[(l[::-1],r[::-1]) for l,r in rs] if rev else rs
        l=min((l for l,r in rules),key=len)
        seen=set()
        for pat in sorted({l[i:j] for i in range(len(l)) for j in range(i+1,len(l)+1)},key=lambda w:(len(w),w)):
            m=len(pat)
            def dest(i,a):
                s=pat[:i]+(a,)
                return max(k for k in range(m) if s[len(s)-k:]==pat[:k])
            edges=[dest(i,a) for i,a in product(range(m),range(n))]
            for reset in range(m):
                edges[(m-1)*n+pat[-1]]=reset
                if tuple(edges) in seen:
                    continue
                seen.add(tuple(edges))
                def path(q,w):
                    ks=[]
                    for a in w:
                        k=q*n+a
                        ks.append(k)
                        q=edges[k]
                    return q,ks
                paths=[]
                for (lhs,rhs),q in product(rules,range(m)):
                    i,x=path(q,lhs)
                    j,y=path(q,rhs)
                    if i!=j:
                        break
                    paths.append((x,y))
                else:
                    for hit in sorted(set(paths[0][0])):
                        if any(x.count(hit)<y.count(hit) for x,y in paths):
                            continue
                        factor=[0]*(m*n)
                        factor[hit]=max(len(r) for l,r in rules)+1
                        def row(x,y):
                            d=[0]*(m*n)
                            for w,p in [(x,1),(y,-1)]:
                                for k in w:
                                    d[k]+=p
                                    p*=1+factor[k]
                            return tuple(d)
                        ds=set(row(x,y) for x,y in paths)
                        if any(max(d)<=0 for d in ds):
                            continue
                        # A nonnegative linear combination with every entry <=0
                        # precludes a strictly positive dot product.
                        if max(map(sum,zip(*ds)))<=0:
                            continue
                        # Prefer simple letter counts when they suffice.
                        costs=next((v for v in [[int(k%n==a) for k in range(m*n)]
                                                for a in range(n)]
                                    if all(sum(a*b for a,b in zip(v,d))>0 for d in ds)),None)
                        if costs is None:
                            costs=linear_costs(ds,m*n)
                        if costs:
                            line=" ".join(["V" if rev else "U",str(m),str(n),encode(edges),encode(costs),encode(factor)])
                            if not verify(rs,line):
                                raise ValueError("bad proposal")
                            return line


def linear_costs(ds,size):
    import z3
    from automata import integer_values
    solver=z3.SolverFor("QF_LRA")
    c=z3.RealVector("edge",size)
    solver.add([v>=0 for v in c])
    for d in sorted(ds):
        solver.add(sum(v*a for v,a in zip(c,d) if a)>0)
    return integer_values(solver,c)
