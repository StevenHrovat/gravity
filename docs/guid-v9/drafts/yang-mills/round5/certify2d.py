"""Certified (interval arithmetic, mpmath.iv, outward rounding) statements for 2D SU(2) Yang-Mills with the heat-kernel
action. Torus twist ratio      r(t) = sum (-1)^(n-1) e^{-t n^2} / sum e^{-t n^2}
       pointwise (annulus) c(t) = sum (-1)^(n-1) n^2 e^{-t n^2} / sum n^2 e^{-t n^2} = K_t(-1)/K_t(1)
t = g^2 * Area / 8 (dimensionless physical size squared; box doubling = t -> 4t). Both are exactly cutoff independent
(heat-kernel action: decimation is exact). Claims certified here:
 (C1) r and c are strictly increasing in t on [T0, T1] (derivative numerator > 0 on every mesh cell);
 (C2) r(TR) > sqrt2-1 and c(TC) > sqrt2-1 at the stated points;  (C3) r(T0) < sqrt2-1, c(T0) < sqrt2-1.
The identity c(t) = min over boundary holonomies of the pointwise annulus ratio uses the classical fact that the SU(2)
heat kernel is a decreasing function of the distance from the identity; that fact is NOT certified here."""
from mpmath import iv, mpf
iv.dps = 30
M = 40
def tail_bound(t0, k):
    # sum_{n>M} n^k e^{-t0 n^2}: terms ratio <= q for n>M, q = ((M+2)/(M+1))^k e^{-t0 (2M+3)} < 1  -> geometric bound
    q = ((iv.mpf(M+2)/(M+1))**k) * iv.exp(-t0*(2*M+3))
    assert q.b < 1
    first = iv.mpf(M+1)**k * iv.exp(-t0*(M+1)**2)
    return (first/(1-q)).b
def deriv_numerator(t0, t1, weight_power):
    """Enclosure of D(t) = sum_{m,n<=M} (-1)^(m-1) w_m w_n (n^2-m^2) e^{-t(m^2+n^2)} over t in [t0,t1], plus tail."""
    tot = iv.mpf(0)
    for m in range(1, M+1):
        for n in range(1, M+1):
            if m == n: continue
            c = (-1)**(m-1) * (m**weight_power) * (n**weight_power) * (n*n - m*m)
            e0 = iv.exp(-iv.mpf(t0)*(m*m+n*n)); e1 = iv.exp(-iv.mpf(t1)*(m*m+n*n))
            # term is monotone in t: its range is between the endpoint values
            a = c*e0; b = c*e1
            tot += iv.mpf([min(a.a, b.a), max(a.b, b.b)])
    # tail: |sum over max(m,n)>M| <= 2 * (sum_m w_m m^2 e_m) * (sum_{n>M} w_n n^2 e_n) + symmetric, crude
    k = 2*weight_power + 2
    full = sum(((iv.mpf(m)**k)*iv.exp(-iv.mpf(t0)*m*m)).b for m in range(1, M+1)) + tail_bound(iv.mpf(t0), k)
    tb = 4 * full * tail_bound(iv.mpf(t0), k)
    tot = tot + iv.mpf([-tb, tb])
    return tot.a, tot.b
def ratio(t, weight_power):
    t = iv.mpf(t)
    A = sum(((-1)**(n-1))*(iv.mpf(n)**weight_power)*iv.exp(-t*n*n) for n in range(1, M+1))
    B = sum((iv.mpf(n)**weight_power)*iv.exp(-t*n*n) for n in range(1, M+1))
    tb = tail_bound(t, weight_power)
    A = A + iv.mpf([-tb, tb]); B = B + iv.mpf([0, tb])
    return A/B
target = iv.sqrt(2) - 1
for name, w, Tcross, T0, T1, STEPS in [("torus r", 0, '0.3', mpf('0.1'), mpf('1.0'), 900),
                                       ("pointwise c", 2, '0.8', mpf('0.3'), mpf('1.0'), 2800)]:
    worst = None; ok = True
    for k in range(STEPS):
        a = T0 + (T1-T0)*k/STEPS; b = T0 + (T1-T0)*(k+1)/STEPS
        lo, hi = deriv_numerator(a, b, w)
        if lo <= 0: ok = False; print("FAIL cell", a, b, lo); break
        worst = lo if worst is None or lo < worst else worst
    r0 = ratio(T0, w); rc = ratio(Tcross, w)
    print(f"{name}: (C1) strictly increasing on [{T0},{T1}] with {STEPS} cells: {ok}; min lower bound of D = {iv.mpf(worst).a if worst is not None else None}")
    print(f"   (C3) value at t={T0}: {r0}  < sqrt2-1: {r0.b < target.a}")
    print(f"   (C2) value at t={Tcross}: {rc}  > sqrt2-1: {rc.a > target.b}")
