"""[measured] probe: CaDiCaL (pysat cadical195) DRUP -> drat-trim LRAT (checked by lrat-check) -> refutation DAGs.
Writes probe/results.tsv. Evidence about one solver's proofs, not about minimal refutations (D6 V.5.3, V.5.4)."""
import os, sys, time, json, subprocess, math
from pysat.solvers import Solver
import families as F, dag as D

T = os.path.join(os.path.dirname(__file__), '..', 'tools-src', 'drat-trim')
W = os.path.join(os.path.dirname(__file__), 'work'); os.makedirs(W, exist_ok=True)
TR_CAP = 60000

def write_cnf(path, nv, cls):
    with open(path, 'w') as fh:
        fh.write(f"p cnf {nv} {len(cls)}\n")
        for c in cls: fh.write(' '.join(map(str, c)) + ' 0\n')

def one(name, nv, cls, tlim=300):
    cnf = f"{W}/{name}.cnf"; drat = f"{W}/{name}.drat"; lrat = f"{W}/{name}.lrat"
    write_cnf(cnf, nv, cls)
    t0 = time.time()
    s = Solver(name='cadical195', bootstrap_with=cls, with_proof=True)
    res = s.solve()
    if res: s.delete(); return None
    proof = s.get_proof(); s.delete()
    with open(drat, 'w') as fh: fh.write('\n'.join(proof) + '\n')
    tsolve = time.time() - t0
    r = subprocess.run([f"{T}/drat-trim", cnf, drat, '-L', lrat, '-t', str(tlim)], capture_output=True, text=True)
    ok_trim = 's VERIFIED' in r.stdout
    r2 = subprocess.run([f"{T}/lrat-check", cnf, lrat], capture_output=True, text=True)
    ok_lrat = 'c VERIFIED' in r2.stdout or 's VERIFIED' in r2.stdout
    steps = D.parse_lrat(lrat, len(cls))
    succ, sink, _ = D.build(steps)
    row = dict(name=name, vars=nv, clauses=len(cls), drup_lines=sum(1 for p in proof if not p.startswith('d')),
               lrat_lines=len(steps), drat_trim_ok=ok_trim, lrat_check_ok=ok_lrat, t_solve=round(tsolve, 2))
    st = D.stats(succ, sink) if len(succ) <= TR_CAP else {}
    row.update({f"lrat_{k}": v for k, v in st.items()})
    bsucc, bsink, _ = D.binary_expand(steps, None)
    row['res_steps'] = sum(1 for ps in bsucc if ps)
    if len(bsucc) <= TR_CAP:
        bst = D.stats(bsucc, bsink)
        row.update({f"bin_{k}": v for k, v in bst.items()})
    for f in (drat,): os.remove(f)
    return row

def main():
    which = sys.argv[1:] or ['php', 'tseitin_grid', 'tseitin_exp', 'rand3']
    rows = []
    out = os.path.join(os.path.dirname(__file__), 'results.jsonl')
    def emit(r):
        if r is None: return
        print(json.dumps(r), flush=True)
        with open(out, 'a') as fh: fh.write(json.dumps(r) + '\n')
    if 'php' in which:
        for n in range(3, 10):
            nv, cls = F.php(n); emit(one(f"php{n}", nv, cls))
    if 'tseitin_grid' in which:
        for w in range(3, 9):
            nv, cls = F.tseitin(*F.torus(w)); emit(one(f"tsgrid{w}", nv, cls))
    if 'tseitin_exp' in which:
        for n in range(10, 42, 4):
            for seed in range(3):
                nv, cls = F.tseitin(*F.random_3_regular(n, seed)); emit(one(f"tsexp{n}_s{seed}", nv, cls))
    if 'tseitin_exp2' in which:
        for n in range(42, 90, 4):
            for seed in range(3):
                nv, cls = F.tseitin(*F.random_3_regular(n, seed)); emit(one(f"tsexp{n}_s{seed}", nv, cls))
    for key, rng_ in (('rand3', range(30, 151, 20)), ('rand3b', range(170, 411, 30))):
      if key not in which: continue
      for n in rng_:
        got, seed = 0, 0
        while got < 3 and seed < 40:
            nv, cls = F.random_3cnf(n, 4.26, 1000 * n + seed); seed += 1
            r = one(f"r3_{n}_s{seed-1}", nv, cls)
            if r: got += 1; emit(r)
main()
