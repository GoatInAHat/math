"""Graph zoo and the three-block grouping bound L(G) (Definition 8.1 of
Tomar, "Euclidean prices for tensors and graphs", Hexagon 2612.00226v4).

Pure standard library; exact rational arithmetic.
"""
from fractions import Fraction
from itertools import combinations, product


def norm_edges(edges):
    return sorted({(min(u, v), max(u, v)) for u, v in edges if u != v})


def cycle(n):
    return n, norm_edges((i, (i + 1) % n) for i in range(n))


def complete(n):
    return n, norm_edges(combinations(range(n), 2))


def mobius_ladder(n):
    """Moebius ladder on n = 2k vertices: cycle C_n plus the k diameters."""
    assert n % 2 == 0
    e = [(i, (i + 1) % n) for i in range(n)] + [(i, i + n // 2) for i in range(n // 2)]
    return n, norm_edges(e)


def wagner():
    return mobius_ladder(8)


def prism(k):
    e = [(i, (i + 1) % k) for i in range(k)] + [(k + i, k + (i + 1) % k) for i in range(k)]
    e += [(i, k + i) for i in range(k)]
    return 2 * k, norm_edges(e)


def moser_spindle():
    # two rhombi (each = two triangles sharing an edge) glued at vertex 0,
    # with the far tips 3 and 6 joined.
    e = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3),
         (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)]
    return 7, norm_edges(e)


def mycielskian(n, edges):
    e = list(edges)
    for (u, v) in edges:
        e.append((u, n + v))
        e.append((v, n + u))
    for u in range(n):
        e.append((n + u, 2 * n))
    return 2 * n + 1, norm_edges(e)


def grotzsch():
    return mycielskian(*cycle(5))


def chvatal():
    e = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
         (0, 5), (0, 6), (1, 7), (1, 8), (2, 9), (2, 10), (3, 11), (3, 5), (4, 6), (4, 7)]
    # standard LCF-free description (networkx chvatal_graph adjacency)
    adj = {0: [1, 4, 6, 9], 1: [2, 5, 7], 2: [3, 6, 8], 3: [4, 7, 9], 4: [5, 8],
           5: [10, 11], 6: [10, 11], 7: [8, 11], 8: [10], 9: [10, 11]}
    e = [(u, v) for u, vs in adj.items() for v in vs]
    return 12, norm_edges(e)


def icosahedron():
    adj = {0: [1, 5, 7, 8, 11], 1: [2, 5, 6, 8], 2: [3, 6, 8, 9], 3: [4, 6, 9, 10],
           4: [5, 6, 10, 11], 5: [6, 11], 7: [8, 9, 10, 11], 8: [9], 9: [10], 10: [11]}
    e = [(u, v) for u, vs in adj.items() for v in vs]
    return 12, norm_edges(e)


def petersen():
    e = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
    e += [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    return 10, norm_edges(e)


def gen_petersen(n, k):
    e = [(i, (i + 1) % n) for i in range(n)] + [(i, i + n) for i in range(n)]
    e += [(n + i, n + (i + k) % n) for i in range(n)]
    return 2 * n, norm_edges(e)


def circulant(n, jumps):
    return n, norm_edges((i, (i + j) % n) for i in range(n) for j in jumps)


def wheel(k):
    """Hub 0 joined to a rim cycle on k vertices (k+1 vertices in total)."""
    e = [(0, i) for i in range(1, k + 1)] + [(i, i % k + 1) for i in range(1, k + 1)]
    return k + 1, norm_edges(e)


def complement(n, edges):
    s = set(edges)
    return n, [(u, v) for u, v in combinations(range(n), 2) if (u, v) not in s]


def omega(x, y, z):
    """The rectangular exponent omega(x,y,z) of Definition 8.1 (exact)."""
    a, b, c = sorted((Fraction(x), Fraction(y), Fraction(z)), reverse=True)
    if (a + b) * c > a * b:
        return (x * y + y * z + z * x) ** 2 / Fraction(4 * x * y * z)
    return a + b


def L_bound(n, edges, want_argmax=False):
    """L(G) = max over maps pi: V -> {0,1,2} of omega(w01, w02, w12).
    Vertex 0 is fixed in class 0 (symmetry of omega)."""
    best, arg = Fraction(-1), None
    cache = {}
    for rest in product(range(3), repeat=n - 1):
        pi = (0,) + rest
        w = [0, 0, 0]
        for u, v in edges:
            a, b = pi[u], pi[v]
            if a != b:
                w[a + b - 1] += 1
        key = tuple(sorted(w))
        val = cache.get(key)
        if val is None:
            val = cache[key] = omega(*w)
        if val > best:
            best, arg = val, (pi, tuple(w))
    return (best, arg) if want_argmax else best


def maxcut(n, edges):
    best = 0
    for mask in range(1 << (n - 1)):
        s = mask << 1
        c = sum(1 for u, v in edges if ((s >> u) ^ (s >> v)) & 1)
        best = max(best, c)
    return best


ZOO = {
    "C5": cycle(5),
    "K4": complete(4),
    "K5": complete(5),
    "W5 (hub + C5)": wheel(5),
    "Moser spindle": moser_spindle(),
    "Wagner M8": wagner(),
    "Moebius ladder M6 = K33": mobius_ladder(6),
    "Moebius ladder M10": mobius_ladder(10),
    "Moebius ladder M12": mobius_ladder(12),
    "Prism 3": prism(3),
    "Prism 5": prism(5),
    "Prism 7": prism(7),
    "Petersen": petersen(),
    "Groetzsch": grotzsch(),
    "Chvatal": chvatal(),
    "Icosahedron": icosahedron(),
    "C7 complement": complement(*cycle(7)),
    "Circulant C8(1,2)": circulant(8, [1, 2]),
    "Circulant C7(1,2)": circulant(7, [1, 2]),
    "Circulant C9(1,2)": circulant(9, [1, 2]),
    "Circulant C8(1,3)=K44": circulant(8, [1, 3]),
    "K7 minus edge": (7, [e for e in complete(7)[1] if e != (0, 1)]),
}

if __name__ == "__main__":
    for name, (n, edges) in ZOO.items():
        deg = [0] * n
        for u, v in edges:
            deg[u] += 1
            deg[v] += 1
        mc = maxcut(n, edges)
        L, (pi, w) = L_bound(n, edges, True)
        print(f"{name:28s} n={n:2d} |E|={len(edges):2d} deg={sorted(set(deg))} "
              f"maxcut={mc:2d} L={L} (~{float(L):.5f}) weights={w} pi={pi}")
