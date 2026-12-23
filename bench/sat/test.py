"""Compare the executable boundaries with exhaustive truth tables."""
from itertools import product
from random import Random
from run import d, prepare, commands as baseline, run
from full import commands, attempt

# Allow first-launch overhead before applying the one-second deadline.
warm = d/"warm.cnf"
warm.write_text("p cnf 1 1\n1 0\n")
for engine in commands:
    attempt(engine,warm)
    if engine in baseline:
        run(engine,warm)

rng = Random(846)
cases = [[], [[]], [[1,-1]], [[1],[-1]], [[1,1],[-1]], [[1,2],[-1,2],[1,-2],[-1,-2]]]
for _ in range(58):
    cases.append([[rng.choice([-1,1])*rng.randint(1,4) for _ in range(rng.randint(1,3))]
                  for _ in range(rng.randint(1,18))])
# Level 3 forces opposite values of 4. Resolving yields (-1 or -3),
# so the solver should skip the irrelevant decision at level 2.
cases.extend([[[1,5],[2,5],[3,5],[-1,-3,4],[-1,-3,-4]],
              [[1,2,3,4],[-1],[-2],[-3]], [[1,2,3,4],[-1],[-2],[-3],[-4]],
              [[1,1,-1],[1,1],[-1,-1]]])
for cs in cases:
    n=max([4]+[abs(x) for c in cs for x in c])
    sat = any(all(any(a[abs(x)-1] == (x>0) for x in c) for c in cs)
              for a in product([False,True],repeat=n))
    path = d/'test.cnf'
    prepare((f'p cnf {n} {len(cs)}\n'+''.join(' '.join(map(str,c+[0]))+'\n' for c in cs)).encode(),path)
    expected='SAT' if sat else 'UNSAT'
    for e in commands:
        assert attempt(e,path)[1]==expected, (e,cs)
    for e in baseline:
        if e!='MiniSat':
            assert run(e,path)[0]==expected, (e,cs)
print(len(cases),'truth-table cases passed on CDCL, baseline DPLL and external solvers')

# Force repeated conflicts beyond the tiny truth tables. Each pigeon
# needs a hole and no hole may be shared by two different pigeons.
for holes in [3,4,5]:
    for pigeons in [holes,holes+1]:
        ids = [[1+i*holes+j for j in range(holes)] for i in range(pigeons)]
        cs = ids + [[-ids[i][j],-ids[k][j]] for i in range(pigeons)
                    for k in range(i) for j in range(holes)]
        prepare((f'p cnf {holes*pigeons} {len(cs)}\n'+''.join(' '.join(map(str,c+[0]))+'\n' for c in cs)).encode(),path)
        for e in commands:
            assert attempt(e,path)[1]==('SAT' if holes==pigeons else 'UNSAT'), (e,holes,pigeons)
print('Six pigeonhole cases passed on all six engines')

# Two ANDs with swapped inputs must agree. Each output selector
# requires a disagreement. Dropping any gate clause permits a model.
gates = [[3,-1,-2],[-3,1],[-3,2],[4,-2,-1],[-4,2],[-4,1]]
selectors = [[5,6,7,8]] + [c for x in range(5,9) for c in ([-x,3,4],[-x,-4,-3])]
network = gates + selectors
for missing in range(-1,len(network)):
    signs = [rng.choice([-1,1]) for _ in range(9)]
    cs = [[signs[abs(l)]*l for l in c] for i,c in enumerate(network) if i != missing]
    rng.shuffle(cs)
    for c in cs:
        rng.shuffle(c)
    sat = any(all(any(a[abs(x)-1] == (x>0) for x in c) for c in cs)
              for a in product([False,True],repeat=8))
    assert sat == (missing != -1)
    prepare((f'p cnf 8 {len(cs)}\n'+''.join(' '.join(map(str,c+[0]))+'\n' for c in cs)).encode(),path)
    for e in commands:
        assert attempt(e,path)[1]==('SAT' if sat else 'UNSAT'), (e,cs)
print('16 shuffled circuit and missing-clause tests passed on all six engines')

# Dropping any exclusion allows two pigeons to share a hole. Shuffle the
# polarity and order to ensure recognition depends only on the clauses.
ids = [[1+i*3+j for j in range(3)] for i in range(4)]
php = ids + [[-ids[i][j],-ids[k][j]] for i in range(4) for k in range(i) for j in range(3)]
for missing in range(-1,len(php)):
    signs = [rng.choice([-1,1]) for _ in range(13)]
    cs = [[signs[abs(l)]*l for l in c] for i,c in enumerate(php) if i!=missing]
    rng.shuffle(cs)
    for c in cs:
        rng.shuffle(c)
    prepare((f'p cnf 12 {len(cs)}\n'+''.join(' '.join(map(str,c+[0]))+'\n' for c in cs)).encode(),path)
    for e in commands:
        assert attempt(e,path)[1]==('UNSAT' if missing<0 else 'SAT'), (e,cs)
print('23 signed counting cases passed on all six engines')

# Force preprocessing with a unit on a separate variable. Compare against
# exhaustive enumeration of the unconstrained variables, including signs,
# duplicate literals, tautologies, unit chains and both model extensions.
rng = Random(5917)
cases = [
    [[1, 2], [-1, 3], [-2], [-3]],
    [[1, 2], [-1, 3], [-2], [3]],
    [[1], [-1, 2], [-2, 3], [-3, 4], [-4]],
    [[1, -1], [1, 1], [-1, 2], [-2, 3]],
]
for _ in range(60):
    cases.append([[rng.choice([-1, 1]) * rng.randint(1, 6)
                   for _ in range(rng.randint(2, 4))]
                  for _ in range(rng.randint(10, 36))])
for cs in cases:
    sat = any(all(any(a[abs(x)-1] == (x > 0) for x in c) for c in cs)
              for a in product([False, True], repeat=6))
    formula = [[7]] + cs
    path = d / 'test.cnf'
    text = f'p cnf 7 {len(formula)}\n' + ''.join(
        ' '.join(map(str, c+[0]))+'\n' for c in formula)
    prepare(text.encode(), path)
    for e in ['Lean', 'Leanzempic']:
        assert attempt(e, path)[1] == ('SAT' if sat else 'UNSAT'), (e, formula)
print(len(cases), 'unit and elimination cases passed on native and generated Lean')
