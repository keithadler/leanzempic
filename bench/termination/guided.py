"""Generate proof proposals only. No solver result is trusted by the checker."""
from collections import Counter
from itertools import product
from math import lcm
from pathlib import Path
import time
import z3
from plans import replay, residual


def integers(s, variables):
    if s.check() != z3.sat:
        return None
    model = s.model()
    vals = [model.eval(x, model_completion=True).as_fraction() for x in variables]
    scale = lcm(*(v.denominator for v in vals))
    return [int(scale*v) for v in vals]


def components(edges):
    # Mutual reachability partitions the defined heads. Alphabets here have <=15 IDs.
    reach = {x: {x} | heads for x, heads in edges.items()}
    for pivot in edges:
        for targets in reach.values():
            if pivot in targets:
                targets.update(reach[pivot])
    return {x: min(y for y in reach[x] if x in reach[y]) for x in edges}


def difference(l, r, factors):
    diff = Counter()
    for word, sign in ((l,1),(r,-1)):
        m = sign
        for i in word:
            diff[i] += m
            m *= factors[i]
    return tuple(sorted((i,a) for i,a in diff.items() if a))


def expr(diff, values):
    return sum((a*values[i] for i,a in diff), z3.RealVal(0))


def linear(rs, factors):
    # Fix the slopes, synthesize nonnegative translations. Nonzero slack
    # eliminates at least one rule. Rational solutions scale to natural numbers.
    from math import prod
    if any(prod(factors[i] for i in l) < prod(factors[i] for i in r) for l,r in rs):
        return None
    diffs = {difference(l,r,factors) for l,r in rs}
    diffs.discard(())
    if not diffs or not any(any(a>0 for i,a in d) for d in diffs):
        return None
    v = z3.RealVector("u", len(factors))
    s = z3.SolverFor("QF_LRA")
    s.set(rlimit=100000)
    s.add([x>=0 for x in v])
    terms = [expr(d,v) for d in sorted(diffs)]
    s.add([x>=0 for x in terms]+[z3.Sum(terms)>=1])
    u = integers(s,v)
    if u is None:
        return None
    return " ".join(f"{a-1},0,{x},0,0,1" for a,x in zip(factors,u))


def graph(rs, n):
    if not rs or any(not l for l,r in rs):
        return None
    heads = {l[0] for l,r in rs}
    edges = {i:set() for i in heads}
    pairs = []
    for l,r in rs:
        for k,j in enumerate(r):
            if j in heads:
                edges[l[0]].add(j)
                pairs.append((l[0],l[1:],j,r[k+1:]))
    comp = components(edges)
    # The weak measure is shared. Only edges inside an SCC need constraints
    # on marked offsets. Cross-component drops are added in reverse DAG order.
    v = z3.RealVector("v", n)
    d = z3.RealVector("d", n)
    s = z3.SolverFor("QF_LRA")
    s.set(rlimit=250000)
    s.add([x>=0 for x in v+d])
    ones = (1,)*n
    for diff in sorted({difference(l,r,ones) for l,r in rs}):
        s.add(expr(diff,v)>=0)
    for i,l,j,r in pairs:
        if comp[i] == comp[j]:
            s.add(expr(difference(l,r,ones),v)+d[i]-d[j]>=1)
    values = integers(s, v+d)
    if values is None:
        return None
    u, offset = values[:n], values[n:]
    dag = {c: [] for c in comp.values()}
    for i,l,j,r in pairs:
        if comp[i] != comp[j]:
            gap = 1 + offset[j] - offset[i] + sum(u[x] for x in r) - sum(u[x] for x in l)
            dag[comp[i]].append((comp[j],gap))
    shifts = {}
    def lift(c):
        if c not in shifts:
            shifts[c] = max([0]+[gap+lift(child) for child,gap in dag[c]])
        return shifts[c]
    for i in heads:
        offset[i] += lift(comp[i])
    return " ".join(f"0,0,{x},0,1,{y}" for x,y in zip(u,offset))


def solve(rs, n):
    stages = []
    while rs:
        t = linear(rs,(1,)*n)
        if t is None:
            break
        stage = "F "+t
        stages.append(stage)
        rs = residual(rs,stage)
    if not rs:
        return stages
    both = [(False,rs),(True,[(l[::-1],r[::-1]) for l,r in rs])]
    if len(rs)<=40:
        for rev,rules in both:
            t = graph(rules,n)
            if t:
                return stages+[("H " if rev else "G ")+t]
    while rs:
        profiles = [(b,)*n for b in (2,3,8)]
        if n<=3:
            profiles += [p for p in product((1,2,3),repeat=n) if len(set(p))>1]
        found = False
        for slopes in profiles:
            for rev in (False,True):
                rules = [(l[::-1],r[::-1]) for l,r in rs] if rev else rs
                t = linear(rules,slopes)
                if t:
                    stage = ("R " if rev else "F ")+t
                    stages.append(stage)
                    rs = residual(rs,stage)
                    found = True
                    break
            if found:
                break
        if not found:
            return None
    return stages


def guided(out, systems, cubes):
    start = time.perf_counter()
    old = (out/"plan.txt").read_text().splitlines()
    proposals, labels = [], []
    for j,(rs,base,raw) in enumerate(zip(systems,old,cubes,strict=True)):
        parts = raw.split(";")
        flag = parts.pop()
        steps = [("B" if part[0]=="R" else "C")+part[1:] for part in parts]
        if flag=="Y":
            proposal,label = steps,"cube"
        elif replay(rs,base):
            proposal,label = base.split(";"),"prior"
        else:
            n = 1+max(x for pair in rs for w in pair for x in w)
            proposal,label = None,"unknown"
            prefixes = [steps,base.split(";")[:-1],[]]
            seen = set()
            for prefix in prefixes:
                rest = residual(rs,";".join(prefix) or "-")
                if tuple(rest) in seen:
                    continue
                seen.add(tuple(rest))
                suffix = solve(rest,n)
                if suffix is not None:
                    label = "graph" if suffix and suffix[-1][0] in 'GH' else "linear"
                    proposal = prefix+suffix
                    break
            if proposal is None:
                proposal = steps+["C"+" 0,0,0,1,0,1,0,0,0,0,1,0"*n]
        plan = ";".join(proposal) or "-"
        ok = replay(rs,plan)
        if ok != (label!="unknown"):
            raise ValueError((j,label,plan))
        proposals.append(plan)
        labels.append(label)
        if j%200==199:
            print(j+1,Counter(labels),flush=True)
    print("Guided search and validation",round(time.perf_counter()-start,3),Counter(labels),flush=True)
    (out/"guided.txt").write_text("\n".join(proposals)+"\n")
    (out/"origins.txt").write_text("\n".join(labels)+"\n")
    return [int(x!="unknown") for x in labels]


if __name__ == "__main__":
    out=Path("../../build/termination/full")
    systems=[ [tuple(tuple(map(int,w.split(','))) if w else () for w in p.split('>'))
                for p in line.split()] for line in (out/"systems.txt").read_text().splitlines()]
    guided(out, systems, (out/"cubes.raw").read_text().splitlines())
