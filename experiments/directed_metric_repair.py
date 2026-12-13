#!/usr/bin/env python3
"""Exact rational solver & verifier for Family 001 (Directed Metric Repair).

Computes for any finite log-kernel matrix L (over exact Fraction):
  1. Calibrated costs c[i][j] = L[i][i] - L[i][j].
  2. Exact minimax repair distortion epsilon_* = max(0, max_{1<=k<=n} (c[i0][ik] - walkCost) / k)
     via exact dynamic programming over walks of length 1..n (sufficient by pigeonhole cycle
     decomposition) along with an explicit witness walk attaining epsilon_*.
  3. Constructive nonnegative directed pseudometric d and key biases b via Bellman-Ford
     shortest-path closure on shifted weights w(i,j) = 0 if i=j else c(i,j) + epsilon_*
     followed by Johnson potentials p[j] = min_s D[s][j], b[i] = -p[i], d[i][j] = D[i][j] + p[i] - p[j].
  4. Diagnostics: max cycle circulation (rules out exact-1-form Randers gauges) and
     Berg-Nikolaev 4-point CAT(0) quadrilateral violations on the symmetrized repaired metric.

Pure Python 3 stdlib; exact Fraction arithmetic throughout.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import random
from typing import Dict, List, Optional, Tuple


def calib_costs(L: List[List[Fraction]]) -> List[List[Fraction]]:
    n = len(L)
    return [[L[i][i] - L[i][j] for j in range(n)] for i in range(n)]


def exact_repair_certificate(
    L: List[List[Fraction]],
) -> Dict[str, object]:
    """Compute exact epsilon_*, witness walk, and optimal (d, b)."""
    n = len(L)
    assert n >= 1
    c = calib_costs(L)

    # DP: dp[k][i][j] = minimum walkCost of a walk of EXACT length k from i to j
    # (k = 1..n). Because any walk of length > n decomposes into simple cycles (len <= n)
    # and a simple path (len <= n - 1), maximizing (c[i][j] - dp[k][i][j]) / k over
    # 1 <= k <= n yields the EXACT supremum over ALL k >= 1!
    dp: List[List[List[Optional[Fraction]]]] = [
        [[None] * n for _ in range(n)] for _ in range(n + 1)
    ]
    parent: List[List[List[Optional[int]]]] = [
        [[None] * n for _ in range(n)] for _ in range(n + 1)
    ]

    for i in range(n):
        for j in range(n):
            dp[1][i][j] = c[i][j]
            parent[1][i][j] = i

    for k in range(2, n + 1):
        for i in range(n):
            for j in range(n):
                best_val: Optional[Fraction] = None
                best_u: Optional[int] = None
                for u in range(n):
                    prev = dp[k - 1][i][u]
                    if prev is None:
                        continue
                    cand = prev + c[u][j]
                    if best_val is None or cand < best_val:
                        best_val = cand
                        best_u = u
                dp[k][i][j] = best_val
                parent[k][i][j] = best_u

    eps = Fraction(0)
    witness: Optional[Tuple[int, int, int]] = None  # (k, i, j)
    for k in range(1, n + 1):
        for i in range(n):
            for j in range(n):
                wcost = dp[k][i][j]
                assert wcost is not None
                ratio = (c[i][j] - wcost) / k
                if ratio > eps:
                    eps = ratio
                    witness = (k, i, j)

    witness_walk: List[int] = []
    if witness is not None:
        k, i0, cur = witness
        rev = [cur]
        step = k
        while step > 1:
            u = parent[step][i0][cur]
            assert u is not None
            rev.append(u)
            cur = u
            step -= 1
        rev.append(i0)
        witness_walk = list(reversed(rev))

    # Shifted edge weights w[i][j] = 0 if i == j else c[i][j] + eps
    w = [
        [Fraction(0) if i == j else c[i][j] + eps for j in range(n)]
        for i in range(n)
    ]

    # Bellman-Ford shortest-path closure D = bfDist(w, n - 1)
    D = [row[:] for row in w]
    for _ in range(n - 1):
        nxt = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                nxt[i][j] = min(D[i][u] + w[u][j] for u in range(n))
        D = nxt

    # Johnson potential p[j] = min_s D[s][j], b[i] = -p[i], d[i][j] = D[i][j] + p[i] - p[j]
    p = [min(D[s][j] for s in range(n)) for j in range(n)]
    b = [-p[i] for i in range(n)]
    d = [[D[i][j] + p[i] - p[j] for j in range(n)] for i in range(n)]

    # Verify all axioms and exact row oscillation
    for i in range(n):
        assert d[i][i] == 0, f"diag nonzero at {i}"
        for j in range(n):
            assert d[i][j] >= 0, f"negative d[{i}][{j}]={d[i][j]}"
            for k in range(n):
                assert d[i][k] <= d[i][j] + d[j][k], "triangle violation"

    max_osc = Fraction(0)
    for i in range(n):
        row_r = [L[i][j] + d[i][j] - b[j] for j in range(n)]
        osc = max(row_r) - min(row_r)
        if osc > max_osc:
            max_osc = osc

    assert max_osc <= eps, f"osc {max_osc} > eps {eps}"

    # Verify exact match with witness lower bound
    if witness_walk:
        k = len(witness_walk) - 1
        wcost = sum(
            (c[witness_walk[t]][witness_walk[t + 1]] for t in range(k)),
            Fraction(0),
        )
        lb = (c[witness_walk[0]][witness_walk[-1]] - wcost) / k
        assert lb == eps and max_osc == eps, (lb, eps, max_osc)

    # Diagnostics: max triangle circulation and Berg-Nikolaev violation on symmetrized d
    max_3cycle_circ = Fraction(0)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                circ = abs(
                    (d[i][j] - d[j][i])
                    + (d[j][k] - d[k][j])
                    + (d[k][i] - d[i][k])
                )
                if circ > max_3cycle_circ:
                    max_3cycle_circ = circ

    dsym = [[(d[i][j] + d[j][i]) / 2 for j in range(n)] for i in range(n)]
    max_bn_viol = Fraction(0)
    for a in range(n):
        for bb in range(a + 1, n):
            for cc in range(bb + 1, n):
                for dd in range(cc + 1, n):
                    for (u, v, x, y) in [
                        (a, bb, cc, dd),
                        (a, cc, bb, dd),
                        (a, dd, bb, cc),
                    ]:
                        viol = (
                            dsym[u][v] ** 2
                            + dsym[x][y] ** 2
                            - (
                                dsym[u][x] ** 2
                                + dsym[x][v] ** 2
                                + dsym[v][y] ** 2
                                + dsym[y][u] ** 2
                            )
                        )
                        if viol > max_bn_viol:
                            max_bn_viol = viol

    return {
        "epsilon_star": eps,
        "max_row_osc": max_osc,
        "witness_walk": witness_walk,
        "d": d,
        "b": b,
        "max_3cycle_circulation": max_3cycle_circ,
        "max_bn_quad_violation": max_bn_viol,
    }


def run_self_tests() -> None:
    rng = random.Random(20261212)

    # Test 1: Exact directed metric + key bias => epsilon_* == 0
    n = 6
    pts = [Fraction(rng.randint(-10, 10)) for _ in range(n)]
    f = [Fraction(rng.randint(-5, 5), 2) for _ in range(n)]
    b_true = [Fraction(rng.randint(-6, 6), 3) for _ in range(n)]
    a_true = [Fraction(rng.randint(-4, 4)) for _ in range(n)]
    L_exact = [
        [a_true[i] - (abs(pts[i] - pts[j]) + f[j] - f[i]) + b_true[j] for j in range(n)]
        for i in range(n)
    ]
    res1 = exact_repair_certificate(L_exact)
    assert res1["epsilon_star"] == 0, res1
    assert res1["max_3cycle_circulation"] == 0, res1

    # Test 2: Pure directed cycle (non-potential asymmetry) => epsilon_* == 0, nonzero circulation!
    # d(0->1)=1, d(1->2)=1, d(2->0)=1; reverse = 2 => valid directed metric, circulation = -3 != 0
    d_cyc = [
        [Fraction(0), Fraction(1), Fraction(2)],
        [Fraction(2), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(2), Fraction(0)],
    ]
    L_cyc = [[-d_cyc[i][j] for j in range(3)] for i in range(3)]
    res2 = exact_repair_certificate(L_cyc)
    assert res2["epsilon_star"] == 0, res2
    assert res2["max_3cycle_circulation"] == 3, res2

    # Test 3: 30 random adversarial rational log-kernels (exact minimax equality!)
    nonzero_cases = 0
    for trial in range(30):
        m = rng.randint(3, 7)
        L_rand = [
            [Fraction(rng.randint(-20, 20), rng.randint(1, 5)) for _ in range(m)]
            for _ in range(m)
        ]
        res = exact_repair_certificate(L_rand)
        assert res["max_row_osc"] == res["epsilon_star"], (trial, res["max_row_osc"], res["epsilon_star"])
        if res["epsilon_star"] > 0:
            nonzero_cases += 1

    print(
        f"PASS: all 32 exact rational directed-metric repair tests verified "
        f"({nonzero_cases}/30 random adversarial cases had exact nonzero epsilon_* = max_row_osc; "
        f"Randers zero-circulation and directed-cycle nonzero-circulation verified)."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Exact rational directed-metric repair verifier")
    parser.add_argument("--self-test", action="store_true", help="Run exact verification suite")
    args = parser.parse_args()
    if args.self_test:
        run_self_tests()
    else:
        run_self_tests()
