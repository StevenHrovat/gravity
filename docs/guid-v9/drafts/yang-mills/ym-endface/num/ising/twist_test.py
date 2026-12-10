"""Contrast test: twist (antiperiodic-boundary) ratio r(L) = Z_ap/Z_p on an L x L torus, 2D Ising, exact
(Kaufman products, validated against the brute transfer matrix in kaufman.py for L <= 7). Angle theta = arctan r."""
import numpy as np
from kaufman import Ys, comb
Kc = 0.5*np.log(1+np.sqrt(2))
def ratio(L, K):
    sg, lg = Ys(L, L, K)
    vp, m1 = comb((1,1,1,1), sg, lg); va, m2 = comb((1,1,-1,-1), sg, lg)
    return va/vp
deg = lambda r: np.degrees(np.arctan(r))
if __name__ == '__main__':
    Ls = [4,8,16,32,64,128,256,512]
    rstar = 2**0.25/(2+2**0.25)
    print(f"CFT square-torus value r* = 2^(1/4)/(2+2^(1/4)) = {rstar:.6f}, angle {deg(rstar):.3f} deg; pi/8 = 22.5 deg")
    print("\nTable A: r(L) and angle (deg); K = Kc*(1+t)")
    ts = [-0.05, -0.02, 0.0, 0.02, 0.05]
    print("L     " + "".join(f"  t={t:+.2f}         " for t in ts))
    data = {}
    for L in Ls:
        row = []
        for t in ts:
            r = ratio(L, Kc*(1+t)); data[(L,t)] = r
            row.append(f"  {r:.5f} ({deg(r):6.2f})")
        print(f"{L:<5}" + "".join(row))
    print("\nTable B: step map at T_c: theta(2L) - theta(L) (deg)")
    for L in Ls[:-1]:
        print(f"L={L:<4} {deg(data[(L,0.0)]):.4f} -> {deg(data[(2*L,0.0)]):.4f}  step {deg(data[(2*L,0.0)])-deg(data[(L,0.0)]):+.5f}")
    # scaling collapse on the high-T branch: theta as function of L/xi, xi^-1 = -log tanh K - 2K
    print("\nTable C: high-T branch (K<Kc): pairs (theta(L), theta(2L)) for several K: one curve tau, fixed point at theta*")
    for t in [-0.01, -0.02, -0.05, -0.1]:
        K = Kc*(1+t); xi = 1/(-np.log(np.tanh(K)) - 2*K)
        pr = []
        for L in [8,16,32,64,128,256]:
            a, b = deg(ratio(L,K)), deg(ratio(2*L,K))
            pr.append(f"L/xi={L/xi:6.2f}: {a:5.2f}->{b:5.2f}")
        print(f"t={t:+.2f} xi={xi:7.2f} | " + " | ".join(pr))
    # crossing of pi/8 at fixed L/xi (uniform in the cutoff) on the high-T branch
    print("\nTable D: high-T branch, box size L_h where theta first exceeds 22.5 deg (scan L=4..4096), in units of xi")
    for t in [-0.1, -0.05, -0.02, -0.01, -0.005]:
        K = Kc*(1+t); xi = 1/(-np.log(np.tanh(K)) - 2*K)
        Lh = next(L for L in range(4, 4097, 2) if deg(ratio(L,K)) > 22.5)
        print(f"t={t:+.3f} xi={xi:8.2f}  L_h={Lh:5d}  L_h/xi={Lh/xi:.3f}")
