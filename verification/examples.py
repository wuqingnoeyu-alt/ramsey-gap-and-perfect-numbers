"""Finite tests of the table in Section 3, using only Python's standard library."""
from functools import lru_cache
from itertools import combinations


def require(test):
    if not test:
        raise ValueError("graph check failed")


def circulant(n, steps):
    return [{(v + d * s) % n for d in (-1, 1) for s in steps} for v in range(n)]


def alpha(graph):
    masks = [sum(1 << j for j in row) for row in graph]

    @lru_cache(None)
    def maximum(S):
        if not S:
            return 0
        bit = S & -S
        rest = S ^ bit
        return max(maximum(rest), 1 + maximum(rest & ~masks[bit.bit_length()-1]))

    return maximum((1 << len(graph))-1)


def check(graph):
    for i, row in enumerate(graph):
        require(i not in row)
        for v in row:
            require(i in graph[v] and not row.intersection(graph[v]))


def independent(graph, vertices):
    return all(y not in graph[x] for x, y in combinations(vertices, 2))


def merge(a, b, K, H, arms, guarded):
    # Use edge (0,1) in both graphs. Find non-neighbors directly.
    def remote(G):
        return set(range(len(G))) - G[0] - G[1] - {0, 1}

    def choose(G):
        return next(S for S in combinations(sorted(remote(G)), a-1) if independent(G, S))

    require(1 in K[0] and 1 in H[0])
    Y, Z = choose(K), choose(H)
    X = [H[i] - {1-i} for i in (0, 1)]
    require(all(w in X[0] | X[1] for w in arms))
    D = [H[w] & remote(H) for w in arms]
    require(not D[0] & D[1])
    rows = {i: (X[i], {i} | D[i]) for i in (0, 1)}
    for y, z in zip(Y, Z):
        extra = {1-i for i in (0, 1) if guarded and z in D[i]}
        rows[y] = (H[z], {z} | extra)
    G = [set(row) for row in H]
    projection = []
    for k in range(len(K)):
        for cross in rows.get(k, [set()]):
            v = len(G)
            G.append(set(cross))
            for x in cross:
                G[x].add(v)
            for u, j in enumerate(projection, len(H)):
                if j in K[k]:
                    G[v].add(u)
                    G[u].add(v)
            projection.append(k)
    require(len(G) == len(H) + len(K) + a + 1)
    check(G)
    if not guarded:
        witness = [1] + [v for v, j in enumerate(projection, len(H)) if j == 0 or j in Y]
        require(len(witness) == a+b+1 and independent(G, witness))
    return G


graphs = {1: circulant(2, [1]), 2: circulant(5, [1]),
          3: circulant(8, [1, 4]), 4: circulant(13, [1, 5])}
for k, graph in graphs.items():
    check(graph)
    require(alpha(graph) == k)
for b, arms in [(3, (4, 5)), (4, (5, 6))]:
    for a in range(1, b+1):
        K, H = graphs[a], graphs[b]
        G = merge(a, b, K, H, arms, True)
        value = alpha(G)
        require(value <= a+b)
        print(f"a={a} b={b} order={len(G)} alpha={value} cap={a+b}")
        if a == b:
            bad = alpha(merge(a, b, K, H, arms, False))
            require(bad > a+b)
            print(f"  without extra adjacencies: alpha={bad}, witness size={2*a+1}")
print("PASS: seven constructions and two negative controls.")
