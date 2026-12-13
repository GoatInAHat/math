"""Print the (floating point) dual certificate of the symmetry-reduced LP."""
import sys
import numpy as np
from graphs import ZOO
from kappa_sym import kappa_sym

np.set_printoptions(precision=4, suppress=True, linewidth=200)
for name in sys.argv[1:]:
    n, edges = ZOO[name]
    r = kappa_sym(n, edges)
    print("=====", name, "value", round(r["val"], 6), "orbit reps", r["reps"])
    print("d* per orbit:", np.round(r["x"], 4), " edge orbits:", sorted({r['orb'][e] for e in edges}))
    for y, tag in zip(r["duals"], r["tags"]):
        if abs(y) > 1e-7:
            if tag[0] == "lam":
                print(f"  beta={y:.5f}  lambda={np.round(tag[1], 4)}")
            else:
                a, b, k = tag[1]
                print(f"  mu={y:.5f}  triangle d({a},{b}) <= d({a},{k}) + d({k},{b})   orbits {r['orb'][(min(a,b),max(a,b))]} <= {r['orb'][(min(a,k),max(a,k))]} + {r['orb'][(min(b,k),max(b,k))]}")
