"""Symmetry-reduced numerical exploration of the metric bound kappa_m(G).

Because the feasible set {d pseudometric : C(d) <= 1} is convex and
Aut(G)-invariant and the objective sum_E d is Aut(G)-invariant, the supremum
is attained at an Aut(G)-invariant d.  We therefore optimise over one variable
per orbit of Aut(G) on unordered pairs.

Floating point; used only to *find* certificates, never to verify them.
"""
import itertools
import sys

import numpy as np
from scipy.optimize import linprog

from graphs import ZOO, L_bound, maxcut


def automorphisms(n, edges):
    adj = [[False] * n for _ in range(n)]
    for u, v in edges:
        adj[u][v] = adj[v][u] = True
    deg = [sum(r) for r in adj]
    auts = []
    perm = [-1] * n
    used = [False] * n

    def rec(i):
        if i == n:
            auts.append(tuple(perm))
            return
        for c in range(n):
            if used[c] or deg[c] != deg[i]:
                continue
            if all(adj[i][j] == adj[c][perm[j]] for j in range(i)):
                perm[i] = c
                used[c] = True
                rec(i + 1)
                used[c] = False
                perm[i] = -1

    rec(0)
    return auts


def pair_orbits(n, auts):
    orb = {}
    reps = []
    for p in itertools.combinations(range(n), 2):
        if p in orb:
            continue
        k = len(reps)
        reps.append(p)
        for g in auts:
            q = (min(g[p[0]], g[p[1]]), max(g[p[0]], g[p[1]]))
            orb[q] = k
    return orb, reps


def stqp_max(D):
    """max over the simplex of lam^T D lam by KKT support enumeration (batched)."""
    n = D.shape[0]
    best, arg = 0.0, None
    for k in range(2, n + 1):
        S = np.array(list(itertools.combinations(range(n), k)))
        m = S.shape[0]
        A = np.zeros((m, k + 1, k + 1))
        A[:, :k, :k] = D[S[:, :, None], S[:, None, :]]
        A[:, :k, k] = -1.0
        A[:, k, :k] = 1.0
        b = np.zeros((m, k + 1, 1))
        b[:, k, 0] = 1.0
        det = np.linalg.det(A)
        ok = np.abs(det) > 1e-11
        if not ok.any():
            continue
        sol = np.linalg.solve(A[ok], b[ok])[:, :, 0]
        lam = sol[:, :k]
        val = sol[:, k]
        good = lam.min(axis=1) > -1e-9
        if not good.any():
            continue
        i = np.argmax(np.where(good, val, -1))
        if val[i] > best + 1e-12:
            best = val[i]
            arg = np.zeros(n)
            arg[S[ok][i]] = np.clip(lam[i], 0, None)
            arg /= arg.sum()
    return best, arg


def kappa_sym(n, edges, max_iter=300, verbose=False, tol=1e-9):
    auts = automorphisms(n, edges)
    orb, reps = pair_orbits(n, auts)
    m = len(reps)
    P = list(itertools.combinations(range(n), 2))
    c = np.zeros(m)
    for e in edges:
        c[orb[e]] -= 1.0
    rows, rhs, tags = [], [], []
    seen = set()
    for u, v, w in itertools.combinations(range(n), 3):
        for a, b, k in ((u, v, w), (u, w, v), (v, w, u)):
            key = (orb[(min(a, b), max(a, b))],) + tuple(sorted((orb[(min(a, k), max(a, k))], orb[(min(b, k), max(b, k))])))
            if key in seen or key[0] in key[1:]:
                continue
            seen.add(key)
            r = np.zeros(m)
            r[key[0]] += 1
            r[key[1]] -= 1
            r[key[2]] -= 1
            rows.append(r)
            rhs.append(0.0)
            tags.append(("tri", (a, b, k)))
    lams = []

    def add_lam(lam):
        # symmetrised constraint: average of the quadratic form over the group orbit of lam
        r = np.zeros(m)
        for g in auts:
            for (u, v) in P:
                r[orb[(min(g[u], g[v]), max(g[u], g[v]))]] += 4 * lam[u] * lam[v]
        r /= len(auts)
        rows.append(r)
        rhs.append(1.0)
        tags.append(("lam", np.array(lam)))
        lams.append(np.array(lam))

    for k, (u, v) in enumerate(reps):
        lam = np.zeros(n)
        lam[u] = lam[v] = 0.5
        add_lam(lam)
    add_lam(np.full(n, 1.0 / n))
    val, D, res = None, None, None
    for it in range(max_iter):
        for method in ("highs-ds", "highs", "highs-ipm"):
            res = linprog(c, A_ub=np.array(rows), b_ub=np.array(rhs), bounds=[(0, 1)] * m, method=method)
            if res.status == 0:
                break
        assert res.status == 0, res.message
        x = res.x
        D = np.zeros((n, n))
        for (u, v) in P:
            D[u, v] = D[v, u] = x[orb[(u, v)]]
        val = -res.fun
        q, lam = stqp_max(D)
        if verbose:
            print(f"  it {it}: LP {val:.8f}  C(d)={2*q:.8f}  rows={len(rows)}", flush=True)
        if 2 * q <= 1 + tol:
            break
        add_lam(lam)
    return dict(val=val, D=D, x=res.x, reps=reps, orb=orb, auts=auts, rows=rows, rhs=rhs, tags=tags,
                duals=-res.ineqlin.marginals, converged=(2 * q <= 1 + tol), iters=it + 1)


def report(name, verbose=False):
    n, edges = ZOO[name]
    L = L_bound(n, edges) if n <= 12 else None
    r = kappa_sym(n, edges, verbose=verbose)
    Ls = "?" if L is None else f"{L} (~{float(L):.6f})"
    flag = "" if L is None else ("TIGHT" if abs(r["val"] - float(L)) < 1e-6 else "gap")
    print(f"{name:28s} |Aut|={len(r['auts']):4d} orbits={len(r['reps']):3d} L={Ls:22s} "
          f"kappa_m~{r['val']:.6f} conv={r['converged']} it={r['iters']} {flag}", flush=True)
    return r


if __name__ == "__main__":
    for name in (sys.argv[1:] or list(ZOO)):
        report(name)
