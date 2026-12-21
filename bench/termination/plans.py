"""Exact, independent check of the untrusted C++ search output."""
import subprocess
import time


def product(x, y):
    return tuple(tuple(sum(a*b for a, b in zip(row, col)) for col in zip(*y))
                 for row in x)


def residual(rs, plan):
    if plan == "-":
        return rs
    for stage in plan.split(";"):
        direction, *tokens = stage.split()
        if direction == "J":
            from arctic import remove
            rs = remove(rs, *tokens)
            if rs is None:
                return None
            continue
        if direction in ("G", "H"):
            from full import oracle
            table = [tuple(map(int, token.split(","))) for token in tokens]
            if direction == "H":
                rs = [(l[::-1],r[::-1]) for l,r in rs]
            return [] if oracle(rs,table,True) else None
        if direction not in ("F","R","C","B"):
            raise ValueError(direction)
        matrices = []
        for token in tokens:
            if direction in ("C","B"):
                vals = list(map(int, token.split(",")))
                vals[0] += 1
                matrices.append((vals[:4],vals[4:8],vals[8:],(0,0,0,1)))
                continue
            a, b, u, v, c, d = map(int, token.split(","))
            matrices.append(((a+1, b, u), (c, d, v), (0, 0, 1)))

        def form(w):
            n = len(matrices[0])
            result = tuple(tuple(int(i==j) for i in range(n)) for j in range(n))
            for i in w:
                result = product(result, matrices[i])
            return result

        remaining = []
        for l, r in rs:
            if direction in ("R","B"):
                l, r = l[::-1], r[::-1]
            left, right = form(l), form(r)
            if any(x < y for a, b in zip(left, right) for x, y in zip(a, b)):
                return None
            if left[0][-1] == right[0][-1]:
                remaining.append((l, r))
        rs = remaining
    return rs


def replay(rs,plan):
    return residual(rs,plan) == []


def propose(out, file, systems):
    start = time.perf_counter()
    with file.open() as f:
        rows = subprocess.check_output([out/"plan"], stdin=f, text=True).splitlines()
    elapsed = time.perf_counter()-start
    print(f"Shared proposal search {elapsed:.3f} s", flush=True)
    if len(rows) != len(systems):
        raise ValueError("missing plans")
    plans, answers = [], []
    for i, (row, rs) in enumerate(zip(rows, systems)):
        # For unsuccessful searches try a final word-length measure.
        stages = row.split(";")
        status = stages.pop()
        if status == "N":
            width = 1 + max(x for pair in rs for w in pair for x in w)
            stages.append("F" + " 0,0,1,0,0,1"*width)
        elif status != "Y":
            raise ValueError(status)
        plan = ";".join(stages) or "-"
        ok = replay(rs, plan)
        if status == "Y" and not ok:
            raise ValueError(f"Invalid proposal on system {i}")
        plans.append(plan)
        answers.append(int(ok))
    (out/"plan.txt").write_text("\n".join(plans)+"\n")
    return answers
