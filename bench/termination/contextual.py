"""Compose a small sequential transducer with an existing affine certificate."""
import subprocess

from automata import encode
from block import verify
from morph import transforms


def product_table(row, transforms_by_word, alphabet, states):
    flag, *tokens = row.split()
    size = states * alphabet
    if flag not in ("U", "V") or len(tokens) != 2 * size:
        raise ValueError("invalid parser output")
    destinations = list(map(int, tokens[:size]))
    outputs = list(map(int, tokens[size:]))
    if not all(0 <= i < states for i in destinations):
        raise ValueError("invalid parser state")
    if not all(0 <= i < len(transforms_by_word) for i in outputs):
        raise ValueError("unknown output word")
    # Product state (parser q, seed j) has index m*q+j. Emit an ordinary
    # affine table so that replay needs neither the parser nor its seed.
    m = len(transforms_by_word[0])
    edges = []
    for q in range(states):
        for j in range(m):
            for a in range(alphabet):
                k = q * alphabet + a
                dest, cost, scale = transforms_by_word[outputs[k]][j]
                edges.append((m * destinations[k] + dest, cost, scale - 1))
    return ' '.join([flag, str(states * m), str(alphabet), *map(encode, zip(*edges))])


def find(systems, seeds, exe, alphabet, states, depth):
    results = {}
    for seed in seeds:
        ids = [i for i, (pair,) in systems.items()
               if i not in results and max(pair[0] + pair[1]) == alphabet - 1]
        if not ids:
            break
        ts = transforms(seed, depth)
        data = [f'{len(ts[0])} {len(ts)} {alphabet} {states}']
        data.extend(f'{q} {v} {p}' for letter in ts for q, v, p in letter)
        data.append(str(len(ids)))
        for i in ids:
            data.append(' '.join(''.join(map(str, w)) for w in systems[i][0]))
        rows = subprocess.check_output([exe], input='\n'.join(data) + '\n', text=True)
        for i, row in zip(ids, rows.splitlines(), strict=True):
            if row == '-':
                continue
            line = product_table(row, ts, alphabet, states)
            if verify(systems[i], line):
                results[i] = line
    return results


def refine(out, pending, seeds, methods, proposals):
    """Reuse binary machines on Wenzel rules that still lack a certificate."""
    seeds = sorted({line for line in seeds if line.split()[2] == "2"})
    remaining = {i: rs for i, rs in pending.items() if methods[i] == "unknown"}
    # Alphabet size, parser states, maximum output word length.
    for n, states, depth in [(2, 2, 3), (3, 2, 1), (2, 3, 2)]:
        hits = find(remaining, seeds, out / "parser", n, states, depth)
        for i, cert in hits.items():
            proposals[i] = cert
            methods[i] = "context"
            del remaining[i]


def compact(line):
    """Keep the smallest nonempty forward-closed part reachable from one state."""
    flag, m, n, e, c, f = line.split()
    n = int(n)
    edges, costs, scales = [list(map(int, v.split(','))) for v in (e, c, f)]

    def reachable(start):
        seen = {start}
        queue = [start]
        for q in queue:
            for u in edges[n*q:n*(q+1)]:
                if u not in seen:
                    seen.add(u)
                    queue.append(u)
        return queue

    states = min((reachable(q) for q in range(int(m))), key=len)
    ids = {q: i for i, q in enumerate(states)}
    keys = [q*n + a for q in states for a in range(n)]
    return ' '.join([flag, str(len(states)), str(n),
                     encode(ids[edges[k]] for k in keys),
                     encode(costs[k] for k in keys),
                     encode(scales[k] for k in keys)])


def cascade(out, systems, prior, methods, proposals):
    """Use the first pass's certified products as seeds for a second parser."""
    seeds = sorted({line for line, kind in zip(proposals, methods, strict=True)
                    if kind in ('context', 'transfer') and line.split()[2] == '2'})
    remaining = {i: rs for i, rs in enumerate(systems)
                 if not prior[i] and methods[i] == 'unknown' and len(rs) == 1
                 and all(w and max(w) <= 2 for w in rs[0])}
    for n, states, depth in [(2, 2, 2), (2, 3, 2), (3, 2, 1), (2, 2, 3)]:
        for i, line in find(remaining, seeds, out/'parser', n, states, depth).items():
            cert = compact(line)
            if not verify(remaining[i], cert):
                raise ValueError("compacted table failed exact replay")
            methods[i] = 'cascade'
            proposals[i] = cert
            del remaining[i]
