"""Certify, for 2D SU(2) heat-kernel YM at t = 0.8, that the POINTWISE annulus twist ratio exceeds sqrt2-1 for EVERY pair of
boundary holonomies (no heat-kernel monotonicity assumed).
Annulus kernel: Z(U,V) = sum_n chi_n(U) chi_n(V^-1) e^{-t(n^2-1)} = int dg K_t(U g V^-1 g^-1), with K_t(g) = sum_n n chi_n(g) e^{-t(n^2-1)}
(character orthogonality). Twisted: Z(U,-V) = int dg K_t(-U g V^-1 g^-1). Hence
   Z(U,-V)/Z(U,V) >= min_g K_t(g) / max_g K_t(g) = min_phi K_t(phi) / K_t(0)       (max at identity since |chi_n| <= n, all weights > 0).
chi_n(phi) = sum_{m = -(n-1), step 2}^{n-1} cos(m phi)   (no division; class angle phi in [0, pi]).
Interval arithmetic (mpmath.iv) over 4000 phi-cells; truncation n <= 30 with a rigorous tail bound."""
from mpmath import iv
iv.dps = 30
t = iv.mpf('0.8'); M = 30
def K(phi):
    s = iv.mpf(0)
    for n in range(1, M+1):
        ch = iv.mpf(0)
        for m in range(-(n-1), n, 2):
            ch += iv.cos(m*phi)
        s += n*ch*iv.exp(-t*(n*n-1))
    # tail: |sum_{n>M} n chi_n e| <= sum_{n>M} n^2 e^{-t(n^2-1)} <= geometric bound
    q = (iv.mpf(M+2)/(M+1))**2*iv.exp(-t*(2*M+3)); first = iv.mpf(M+1)**2*iv.exp(-t*((M+1)**2-1))
    tb = (first/(1-q)).b
    return s + iv.mpf([-tb, tb])
pi = iv.pi
CELLS = 4000
mins = None
for k in range(CELLS):
    lo = pi*k/CELLS; hi = pi*(k+1)/CELLS
    v = K(iv.mpf([lo.a, hi.b]))
    mins = v.a if mins is None or v.a < mins else mins
K0 = K(iv.mpf(0)); Kpi = K(pi)
bound = iv.mpf(mins)/K0
target = iv.sqrt(2)-1
print("K_t(0) =", K0, " K_t(pi) =", Kpi, " ratio K(pi)/K(0) =", Kpi/K0)
print("certified lower bound of min_phi K_t(phi) over", CELLS, "cells:", mins)
print("certified lower bound of inf_{U,V} Z(U,-V)/Z(U,V) at t=0.8:", bound.a, " > sqrt2-1 =", target.b, ":", bound.a > target.b)
