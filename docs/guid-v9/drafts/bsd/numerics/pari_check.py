"""GUID v9 / BSD numerics [numerics]: analytic rank estimates (PARI/GP via cypari2) vs. algebraic rank bounds (ellrank, a 2-descent),
for 11a1, 37a1, 389a1, 5077a1. Numerics cannot certify a zero: an analytic rank from ellanalyticrank is a numerical estimate
(derivatives below a threshold are treated as zero). Output: numerics/pari_check.log."""
import cypari2, sys
pari = cypari2.Pari(); pari.allocatemem(2*10**9, silent=True) if hasattr(pari,'allocatemem') else None
pari.set_real_precision(38)
curves = {"11a1": [0,-1,1,-10,-20], "37a1": [0,0,1,-1,0], "389a1": [0,1,1,-2,0], "5077a1": [0,0,1,-7,6]}
out = [f"PARI/GP {pari.version()} via cypari2 {cypari2.__version__}" if hasattr(cypari2,'__version__') else f"PARI/GP {pari('version()')}"]
for name, a in curves.items():
    E = pari.ellinit(a)
    N = pari.ellglobalred(E)[0]
    disc = E[11]   # E.disc
    w = pari.ellrootno(E)
    ar = pari.ellanalyticrank(E)
    rk = pari.ellrank(E)     # [r, R, s, L]: r <= rank <= R, L independent points
    tors = pari.elltors(E)[0]
    out.append(f"{name}: a-invariants {a}; conductor {N}; discriminant {disc}; root number {w}; torsion order {tors}")
    out.append(f"  ellanalyticrank: order {ar[0]}, leading derivative L^(r)(E,1) = {ar[1]}")
    out.append(f"  ellrank (2-descent): {rk[0]} <= rank <= {rk[1]}; independent points found: {rk[3]}")
    for P in rk[3]:
        out.append(f"    point {P}: on curve {pari.ellisoncurve(E, P)}, canonical height {pari.ellheight(E, P)}")
    pts = pari.ellsaturation(E, rk[3], 1000) if len(rk[3]) > 0 else rk[3]
    out.append(f"  after ellsaturation (primes <= 1000): {pts}")
    R = pari.matdet(pari.ellheightmatrix(E, pts)) if len(pts) > 0 else 1
    out.append(f"  regulator (PARI height normalization) {R}")
    r = int(ar[0]); c = pari.ellbsd(E)
    sha_an = ar[1] / (pari.factorial(r) * c * R)
    out.append(f"  ellbsd constant c (BSD predicts L^(r)(E,1)/r! = c*Reg*#Sha): {c}; analytic #Sha = L^(r)(E,1)/(r! c Reg) = {sha_an}")
open("numerics/pari_check.log", "w").write("\n".join(map(str, out)) + "\n")
print("\n".join(map(str, out)))
