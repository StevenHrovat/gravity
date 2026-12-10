#!/usr/bin/env python3
"""[numerical] Path sum of GridPathSum for a cube box of side L in Z^4 (infinite volume, sup distance), d = 7,
rho = (sqrt2-1)^3, with lambda = 1/L, reach(u) <= dist(u, v) + (L - 1) bounded crudely by e^{lam (n + L)}.
ratio = (sum over v in cube, u outside of x^{d(u,v)}/(1-x) e^{lam (n+L)}) / L^4; GridPathSum needs ratio <= gamma < 1."""
import math
x = 7 * (math.sqrt(2) - 1) ** 3
def ratio(L, nmax=400):
    lam = 1.0 / L
    def A(n):  # sum over t in [0,L) of #{s in [t-n, t+n] cap [0, L)}
        return sum(min(L - 1, t + n) - max(0, t - n) + 1 for t in range(L))
    tot, prev = 0.0, 0.0
    for n in range(0, nmax):
        Cn = L ** 4 * (2 * n + 1) ** 4 - A(n) ** 4   # sum over v of #outside u within distance n
        tot += (Cn - prev) * x ** n / (1 - x) * math.exp(lam * (n + L))
        prev = Cn
    return tot / L ** 4
for L in [1, 10, 100, 1000, 10000, 30000, 100000]:
    print(L, f"{ratio(L, nmax=200 if L < 1000 else 120):.4g}")
