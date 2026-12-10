"""[numerics, not proof] Analyse shell_runs/*.json: shift of plaquette observables caused by flipping one frozen boundary link."""
import json, glob, re, sys
import numpy as np
runs = {}
for f in sorted(glob.glob('shell_runs/*.json')):
    m = re.match(r'shell_runs/(su2|u1)_b([\d.]+)_l(\d+)_p(\d)_s(\d)\.json', f)
    if not m: continue
    g, b, l, p, s = m.group(1), float(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5))
    runs.setdefault((g, b, l), {}).setdefault(p, []).append(json.load(open(f)))
out = {}
def stat(rs, o):
    """mean and standard error per bin from block means across all runs of the list"""
    B = np.array([blk for r in rs for blk in r['blocks'][o]])          # (nblocks, nbins)
    return B.mean(0), B.std(0, ddof=1)/np.sqrt(len(B)), len(B)
for (g, b, l), d in sorted(runs.items()):
    if 0 not in d or 1 not in d: continue
    cnt = np.array(d[0][0]['count'])
    for o in d[0][0]['blocks']:
        m0, e0, n0 = stat(d[0], o); m1, e1, n1 = stat(d[1], o)
        D = m1 - m0; E = np.sqrt(e0**2 + e1**2)
        use = cnt > 0
        S_raw = float((cnt*np.abs(D))[use].sum())
        sig = use & (np.abs(D) > 2*E)
        S_sig = float((cnt*np.abs(D))[sig].sum())
        S_up = float((cnt*(np.abs(D)+2*E))[use].sum())
        out[f'{g}_b{b}_l{l}_{o}'] = dict(D=D.tolist(), E=E.tolist(), count=cnt.tolist(), S_raw=S_raw, S_sig=S_sig, S_up=S_up, nblocks=(n0, n1))
        print(f'{g} beta={b} ell={l} obs={o} blocks={n0},{n1}')
        for dd in range(len(D)):
            if cnt[dd] > 0: print(f'   d={dd}: n_plaq={int(cnt[dd]):5d}  shift={D[dd]:+.5f} +- {E[dd]:.5f}   (n*|shift|={cnt[dd]*abs(D[dd]):.3f})')
        print(f'   S_raw={S_raw:.3f}  S_(>2sig)={S_sig:.3f}  S_upper(|D|+2E)={S_up:.3f}   => C_lower=S/12: {S_sig/12:.4f}; required C<=L/436 with L={l-1}: {(l-1)/436:.4f}')
json.dump(out, open('shell_influence_results.json', 'w'), indent=1)
