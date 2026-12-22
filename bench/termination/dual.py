"""Exact oracle and a small portfolio of two-direction scoring machines."""
from itertools import permutations, product


def verify(rules, line):
    tag, n, m, e, c, k, h, d = line.split()
    n, m, k = map(int, (n, m, k))
    e, c, h, d = (list(map(int, s.split(","))) for s in (e, c, h, d))
    if tag != "D" or min(n, m, k) < 1 or min(e+c+h+d) < 0:
        return False
    if [len(t) for t in (e, c, h, d)] != [m*n, m*n, k*n, k*n]:
        return False

    def scan(edges, costs, states, q, word):
        score = 0
        for letter in word:
            j = q*n + letter % n
            score += costs[j]
            q = edges[j] % states
        return q, score

    for l, r in rules:
        for a, b in product(range(n), repeat=2):
            x, y = (a, *l, b), (a, *r, b)
            tie = False
            for q in range(m):
                u, p = scan(e, c, m, q, x)
                v, t = scan(e, c, m, q, y)
                if u != v or p < t:
                    return False
                tie |= p == t
            if tie:
                for q in range(k):
                    u, p = scan(h, d, k, q, reversed(x))
                    v, t = scan(h, d, k, q, reversed(y))
                    if u != v or p <= t:
                        return False
    return True


def block_machine(order):
    """Track a permutation block and a run of its second symbol."""
    n = len(order)
    edges, costs, reverse, bonus = [], [], [], []
    for q, a in product(range(n+2), order):
        # States 1..n record how much of 0,1,...,n-1 has matched.
        # Charge a failed partial match more than a run transition.
        match = 0 < q < n and a == q
        run = q >= n and a == 1
        edges.append(q+1 if match else n+1 if run else int(a == 0))
        costs.append(3 if 0 < q < n and not match else int(q == n+1 and a != 2))
    for q, a in product(range(n+1), order):
        # State 1 marks an active suffix. Extend it through a full block
        # in reverse order, counting a bonus only when the block closes.
        match = 1 <= q < n and a == n-q
        close = q == n and a == 0
        reverse.append(q+1 if match else 2 if q == n and a == n-1 else int(a == 1 or close))
        bonus.append(int(close))

    def encode(values):
        return ",".join(map(str, values))

    return f"D {n} {n+2} {encode(edges)} {encode(costs)} {n+1} {encode(reverse)} {encode(bonus)}"


def propose(rs):
    n = 1 + max(a for l, r in rs for a in l+r)
    orders = list(permutations(range(3)))
    if 3 < n <= 8:
        # Infer the alphabet order directly from full permutation prefixes.
        for l, _ in rs:
            if len(set(l[:n])) == n:
                order = tuple(l[:n].index(a) for a in range(n))
                if order not in orders:
                    orders.append(order)
    for order in orders:
        line = block_machine(order)
        if verify(rs, line):
            return line
