# Numerics sources [numerics]

* `pari_check.py` → `pari_check.log`: PARI/GP 2.19.1 through cypari2 2.2.9 (installed into `../venv`, 2026-12-06).
  `ellanalyticrank` (numerical order of vanishing and leading derivative), `ellrank` (2-descent bounds and points),
  `ellsaturation` (primes ≤ 1000), `ellheightmatrix` (regulator), `ellbsd` (the constant `c` with
  `L^(r)(E,1)/r! = c · Reg · #Sha` predicted by BSD), `ellrootno`, `elltors`, `ellap`.
* `lmfdb_<label>.json`: LMFDB API, fetched 2026-12-06 05:30 (Europe/Berlin), e.g.
  `https://www.lmfdb.org/api/ec_curvedata/?Clabel=389a1&_format=json&_fields=Clabel,lmfdb_label,ainvs,conductor,rank,analytic_rank,torsion,regulator,sha,signD,absD,manin_constant`.
  Human pages: https://www.lmfdb.org/EllipticCurve/Q/11/a/2, .../37/a/1, .../389/a/1, .../5077/a/1.
* Numerics cannot certify a zero of `L(E, s)`; an analytic rank from `ellanalyticrank` is an estimate. LMFDB's `analytic_rank` is
  proved for these curves by others (orders ≤ 3 can be certified: modular symbols / root number for the vanishing, a rigorous
  nonzero bound for the leading derivative); that is recalled, not re-checked here.
