"""Search for an exact rational metric certificate

    sum_{e in E} d(e)  =  sum_j beta_j * q_{a_j}(d)  -  sum_T mu_T * slack_T(d)  -  sum_p nu_p d(p)

with beta, mu, nu >= 0, where for a nonnegative integer mass vector a with total s

    q_a(d) = (4 / s^2) * sum_{u<v} a_u a_v d(u,v)      ( <= C(d) by Zhou's inequality )

and slack_T(d) = d(u,w) + d(w,v) - d(u,v) >= 0 for a triangle inequality T = (u,v;w).
Then sum_E d <= (sum_j beta_j) * C(d) for every pseudometric d.

A floating-point LP proposes the support; the multipliers are then recomputed
in exact rational arithmetic and the identity is checked exactly.
Requires numpy/scipy for the search only.
"""
import itertools
import json
import sys
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

from graphs import ZOO, maxcut


def all_pairs(n):
    return list(itertools.combinations(range(n), 2))


def mass_pool(n, edges, max_support=None):
    """Integer mass vectors: indicator vectors of all subsets of size >= 2,
    plus balanced vectors on every maximum cut (|S'| on S, |S| on S')."""
    pool = []
    for k in range(2, (max_support or n) + 1):
        for S in itertools.combinations(range(n), k):
            a = [0] * n
            for u in S:
                a[u] = 1
            pool.append(tuple(a))
    mc = maxcut(n, edges)
    for mask in range(1, 1 << (n - 1)):
        s = mask << 1
        if sum(1 for u, v in edges if ((s >> u) ^ (s >> v)) & 1) == mc:
            S = [u for u in range(n) if (s >> u) & 1]
            T = [u for u in range(n) if not (s >> u) & 1]
            a = [0] * n
            for u in S:
                a[u] = len(T)
            for u in T:
                a[u] = len(S)
            g = 0
            from math import gcd
            for x in a:
                g = gcd(g, x)
            pool.append(tuple(x // g for x in a))
    return list(dict.fromkeys(pool))


def exact_solve(cols, rhs):
    """Solve sum_j x_j cols[j] = rhs exactly (Fractions); cols must be independent."""
    m, k = len(rhs), len(cols)
    M = [[Fraction(cols[j][i]) for j in range(k)] + [Fraction(rhs[i])] for i in range(m)]
    piv_cols, r = [], 0
    for c in range(k):
        p = next((i for i in range(r, m) if M[i][c] != 0), None)
        if p is None:
            return None
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv_cols.append(c)
        r += 1
    if any(M[i][k] != 0 for i in range(r, m)):
        return None
    return [M[i][k] for i in range(k)]


def find_certificate(n, edges, pool=None, verbose=True):
    P = all_pairs(n)
    idx = {p: i for i, p in enumerate(P)}
    m = len(P)
    pool = pool or mass_pool(n, edges)
    tris = []
    for u, v in P:
        for w in range(n):
            if w != u and w != v:
                tris.append((u, v, w))
    ncol = len(pool) + len(tris) + m
    A = lil_matrix((m, ncol))
    cost = np.zeros(ncol)
    cols = []
    for j, a in enumerate(pool):
        s = sum(a)
        col = {}
        for (u, v) in P:
            if a[u] and a[v]:
                col[idx[(u, v)]] = Fraction(4 * a[u] * a[v], s * s)
        cols.append(col)
        cost[j] = 1.0
    for (u, v, w) in tris:
        col = {idx[(min(u, w), max(u, w))]: Fraction(-1), idx[(min(v, w), max(v, w))]: Fraction(-1), idx[(u, v)]: Fraction(1)}
        cols.append(col)
    for i in range(m):
        cols.append({i: Fraction(-1)})
    for j, col in enumerate(cols):
        for i, x in col.items():
            A[i, j] = float(x)
    b = np.zeros(m)
    for e in edges:
        b[idx[e]] = 1.0
    # tiny cost on triangle/nonnegativity multipliers selects simple certificates
    cost[len(pool):] = 1e-7
    res = linprog(cost, A_eq=A.tocsr(), b_eq=b, bounds=[(0, None)] * ncol, method="highs-ds")
    assert res.status == 0, res.message
    x = res.x
    supp = [j for j in range(ncol) if x[j] > 1e-9]
    if verbose:
        print(f"  float LP value {sum(x[:len(pool)]):.9f}, support size {len(supp)}")
    dense = [[cols[j].get(i, 0) for i in range(m)] for j in supp]
    rhs = [Fraction(int(v)) for v in b]
    sol = exact_solve(dense, rhs)
    if sol is None or any(v < 0 for v in sol):
        return None
    cert = {"n": n, "edges": [list(e) for e in edges], "masses": [], "triangles": [], "nonneg": []}
    total = Fraction(0)
    for j, v in zip(supp, sol):
        if v == 0:
            continue
        if j < len(pool):
            cert["masses"].append({"beta": str(v), "a": list(pool[j])})
            total += v
        elif j < len(pool) + len(tris):
            u, w2, w = tris[j - len(pool)]
            cert["triangles"].append({"mu": str(v), "u": u, "v": w2, "w": w})
        else:
            p = P[j - len(pool) - len(tris)]
            cert["nonneg"].append({"nu": str(v), "pair": list(p)})
    cert["bound"] = str(total)
    return cert


if __name__ == "__main__":
    out = {}
    for name in sys.argv[1:]:
        n, edges = ZOO[name]
        print(name, "maxcut", maxcut(n, edges))
        cert = find_certificate(n, edges)
        if cert is None:
            print("  exact recovery FAILED")
            continue
        print(f"  exact bound {cert['bound']}  masses={len(cert['masses'])} triangles={len(cert['triangles'])} nonneg={len(cert['nonneg'])}")
        for mrow in cert["masses"]:
            print("    beta", mrow["beta"], "a", mrow["a"])
        out[name] = cert
    json.dump(out, open("/tmp/hexscripts/certs_raw.json", "w"), indent=1)
