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
