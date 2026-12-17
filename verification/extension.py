"""Finite checks of the induced extension on p. 5. Standard library only.

Enumerate labeled triangle-free graphs by adding a final vertex whose
neighbors form an independent set. For each eligible graph test one
deterministic choice of the center and its three neighbors.
"""
from itertools import combinations

def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def stable(graph, subset):
    return all(graph[v] & subset == 0 for v in vertices(subset))

def graphs(n, small_alpha=False, graph=()):
    k = len(graph)
    if k == n:
        yield graph
        return
    for x in range(1 << k):
        if not stable(graph, x):
            continue
        if small_alpha:
            others = ((1 << k) - 1) ^ x
            if any(stable(graph, sum(1 << v for v in triple))
                   for triple in combinations(vertices(others), 3)):
                continue
        old = tuple(row | (((x >> i) & 1) << k) for i, row in enumerate(graph))
        yield from graphs(n, small_alpha, old + (x,))

def alpha(g, mask):
    if not mask:
        return 0
    v = (mask & -mask).bit_length() - 1
    rest = mask ^ (1 << v)
    return max(alpha(g, rest), 1 + alpha(g, rest & ~g[v]))

def check(g, c):
    n = len(g)
    old = (1 << n) - 1
    y, u, v = list(vertices(g[c]))[:3]
    common = g[u] & g[v] & ~(g[c] | g[y])
    if common:
        y, u, v = u, v, next(vertices(common))
    remote = old & ~(g[c] | g[y])
    # New vertices are ordered p0, q0, p1, q1.
    adj = [g[c] ^ (1 << y), (1 << c) | (remote & g[u]),
           g[y] ^ (1 << c), (1 << y) | (remote & g[v])]
    h = [row | sum(1 << (n+j) for j, a in enumerate(adj) if (a >> i) & 1)
         for i, row in enumerate(g)]
    h += [a | ((12 if j < 2 else 3) << n) for j, a in enumerate(adj)]
    assert tuple(row & old for row in h[:n]) == g
    assert all(not (row >> i) & 1 and all((h[j] >> i) & 1 for j in vertices(row))
               for i, row in enumerate(h))
    assert all(stable(h, row) for row in h)
    assert alpha(h, (1 << (n+4))-1) <= alpha(g, old) + 1
    return int(bool(common))

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so assertions are enabled.')
    for n in range(4, 9):
        counts = [0, 0]
        for g in graphs(n, small_alpha=(n == 8)):
            c = next((i for i, row in enumerate(g) if row.bit_count() >= 3), None)
            if c is not None:
                counts[check(g, c)] += 1
        print(n, 'alpha<=3' if n == 8 else 'all eligible', sum(counts), counts)
    print('PASS: induced subgraph, symmetry, no loops or triangles, independence bound.')
