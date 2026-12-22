"""Additional proposal searches for the undecided systems only."""
import subprocess

import z3

from automata import build, encode, prefixes, verify
from plans import replay


def synthesize(rules, states, alphabet, reverse):
    """Solve for transitions, costs and continuation gaps simultaneously."""
    solver = z3.SolverFor("QF_LIA")
    solver.set(rlimit=140000)
    edges = z3.IntVector("e", alphabet * states)
    costs = z3.IntVector("c", alphabet * states)
    gaps = z3.IntVector("g", states * states)
    solver.add([v >= 0 for v in edges + costs + gaps])
    solver.add([v < states for v in edges])
    solver.add([gaps[i * states + i] == 0 for i in range(states)])

    def select(values, index):
        if isinstance(index, int):
            return values[index]
        result = values[-1]
        for k in reversed(range(len(values) - 1)):
            result = z3.If(index == k, values[k], result)
        return result

    def path(q, word):
        cost = 0
        for a in reversed(word) if reverse else word:
            cost += select(costs[a::alphabet], q)
            q = select(edges[a::alphabet], q)
        return q, cost

    for left, right in rules:
        for q in range(states):
            i, x = path(q, left)
            j, y = path(q, right)
            solver.add(x > y + select(gaps, i * states + j))
    for i in range(states):
        for j in range(states):
            if i == j:
                continue
            for a in range(alphabet):
                x, y = i * alphabet + a, j * alphabet + a
                successor = edges[x] * states + edges[y]
                solver.add(gaps[i * states + j] + costs[x] >= costs[y] + select(gaps, successor))
    if solver.check() != z3.sat:
        return None
    model = solver.model()

    def values(xs):
        return encode(model.eval(x).as_long() for x in xs)

    return f'{"T" if reverse else "S"} {states} {alphabet} 1 {values(edges)} {values(costs)} {values(gaps)}'


def compact(rules, line):
    """Merge states with equal costs and equivalent successors, then rebuild gaps."""
    tag, m, n, base, edges, costs, _ = line.split()
    m, n = int(m), int(n)
    edges = list(map(int, edges.split(",")))
    costs = list(map(int, costs.split(",")))
    classes = [0] * m
    while True:
        ids = {}
        refined = []
        for state in range(m):
            keys = range(state*n, (state+1)*n)
            signature = tuple((costs[k], classes[edges[k]]) for k in keys)
            refined.append(ids.setdefault(signature, len(ids)))
        if refined == classes:
            break
        classes = refined
    if len(ids) == m:
        return line
    keys = [classes.index(i)*n + a for i in range(len(ids)) for a in range(n)]
    reverse = tag == "T"
    oriented = [(l[::-1], r[::-1]) for l, r in rules] if reverse else rules
    reduced = build(oriented, n, int(base), [classes[edges[k]] for k in keys],
                    [costs[k] for k in keys], reverse)
    return reduced if reduced and verify(rules, reduced) else line


def automaton(rs):
    if len(rs) > 8 or max(len(l+r) for l, r in rs) > 18:
        return None
    n = 1 + max(max(l+r) for l, r in rs)
    if n > 4:
        return None
    if len(rs) <= 6 and max(len(l+r) for l, r in rs) <= 14:
        for states in (2, 3):
            for rev in (False, True):
                line = synthesize(rs, states, n, rev)
                if line and verify(rs, line):
                    return compact(rs, line)
    for k in (2, 0, 3):
        if n**k > 30:
            continue
        for rev in (False, True):
            rules = [(l[::-1], r[::-1]) for l, r in rs] if rev else rs
            line = prefixes(rules, n, 1, rev, memory=k, factors=k == 0)
            if line and verify(rs, line):
                return compact(rs, line)


def mirror(trace):
    """Mirror every endpoint, exchanging the left and right contexts."""
    def flip(word):
        return ",".join(reversed(word.split(",")))

    start, left, right, *steps = trace.split(";")
    result = [flip(start), flip(right), flip(left)]
    for step in steps:
        prefix, lhs, rhs, suffix = step.split("/")
        result.append("/".join(map(flip, (suffix, lhs, rhs, prefix))))
    return ";".join(result)


def refine(out, systems, prior, methods, proposals, traces, groups, rows):
    from targeted import expand, loop_ok
    from dual import propose

    pending = [i for i, label in enumerate(methods) if label == "unknown" and not prior[i]]

    def search(ids, cmd, inputs=rows):
        text = "".join(inputs[i] + "\n" for i in ids)
        data = subprocess.check_output([out / cmd[0], *cmd[1:]], input=text, text=True)
        return zip(ids, data.splitlines(), strict=True)

    # Keep sorted input order because the matrix solver seeds by line number.
    ids = [i for i in pending if groups[i] == "ICFP_2010"]
    for i, line in search(ids, ["tune3", "deep", "focus", "retry"]):
        if line != "-" and replay(systems[i], line):
            methods[i], proposals[i] = "matrix", line
    reverse_rows = [" ".join(",".join(map(str, l[::-1])) + ">" + ",".join(map(str, r[::-1]))
                             for l, r in rules) for rules in systems]
    for i in pending:
        if methods[i] == "unknown":
            line = propose(systems[i])
            if line:
                methods[i], proposals[i] = "dual", line
    for options, reverse in [(["300000", "14", "38", "ordered"], False),
                             (["360000", "9", "20"], False),
                             (["450000", "14", "38", "ordered"], True),
                             (["950000", "11", "25", "ordered"], False),
                             (["1450000", "11", "25", "ordered"], True),
                             (["5100000", "13", "30", "ordered"], False)]:
        ids = [i for i in pending if methods[i] == "unknown" and len(systems[i]) <= 12]
        if int(options[0]) >= 950000:
            # Deep queues are useful for small systems with length-changing rules.
            limit = 2 if int(options[0]) > 2000000 else 9
            ids = [i for i in ids if 2 <= len(systems[i]) <= limit
                   and any(len(l) != len(r) for l, r in systems[i])
                   and max(len(l+r) for l, r in systems[i]) <= 18]
        for i, line in search(ids, ["loops", *options], reverse_rows if reverse else rows):
            if line == "-":
                continue
            if reverse:
                trace = mirror(expand([(l[::-1], r[::-1]) for l, r in systems[i]], line))
            else:
                trace = expand(systems[i], line)
            if not loop_ok(systems[i], trace):
                raise ValueError(f"invalid loop at {i}")
            methods[i], traces[i] = "loop", trace
    for i in pending:
        if methods[i] == "unknown":
            line = automaton(systems[i])
            if line:
                methods[i], proposals[i] = "automaton", line
