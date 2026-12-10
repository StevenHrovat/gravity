"""Growth fits and tables from results.jsonl. Models on log y: poly  log y = a + b log N ; exp  log y = a + b N ;
quasi-poly  log y = a + b (log N)^2.  R^2 on log y, plus leave-last-out prediction error (log10) for the top size."""
import json, math, collections, statistics
rows = [json.loads(l) for l in open('results.jsonl')]
def fam(n):
    if n.startswith('php'): return 'PHP_n'
    if n.startswith('tsgrid'): return 'Tseitin torus'
    if n.startswith('tsexp'): return 'Tseitin 3-regular'
    return 'random 3-CNF 4.26n'
def X(r):  # size parameter N = number of variables
    return r['vars'] if not r['name'].startswith('r3') else r['vars']
groups = collections.defaultdict(lambda: collections.defaultdict(list))
for r in rows: groups[fam(r['name'])][X(r)].append(r)
def lin(xs, ys):
    n = len(xs); mx = sum(xs)/n; my = sum(ys)/n
    sxx = sum((x-mx)**2 for x in xs); sxy = sum((x-mx)*(y-my) for x, y in zip(xs, ys))
    b = sxy/sxx; a = my - b*mx
    ss = sum((y-my)**2 for y in ys); res = sum((y-(a+b*x))**2 for x, y in zip(xs, ys))
    return a, b, (1 - res/ss) if ss > 0 else float('nan')
models = {'poly': lambda N: math.log(N), 'exp': lambda N: N, 'quasi': lambda N: math.log(N)**2}
out = []
def table(metric, label):
    out.append(f"\n### {label}\n")
    out.append("| family | sizes N (vars) | points | metric at largest N (mean) | poly R² (exponent) | quasi-poly R² | exp R² (rate/var) | best by R² | last-point pred. error, log10: poly / quasi / exp |")
    out.append("|---|---|---|---|---|---|---|---|---|")
    for f, g in groups.items():
        Ns = sorted(g); pts = []
        for N in Ns:
            vals = [r[metric] for r in g[N] if r.get(metric)]
            if vals: pts.append((N, statistics.fmean(vals)))
        if len(pts) < 4: out.append(f"| {f} | n/a | {len(pts)} | too few points | | | | | |"); continue
        ys = [math.log(v) for _, v in pts]
        res = {}; pred = {}
        for m, t in models.items():
            xs = [t(N) for N, _ in pts]; res[m] = lin(xs, ys)
            a, b, _ = lin(xs[:-1], ys[:-1]); pred[m] = (a + b*xs[-1] - ys[-1])/math.log(10)
        best = max(res, key=lambda m: res[m][2])
        out.append(f"| {f} | {pts[0][0]}–{pts[-1][0]} | {len(pts)} | {pts[-1][1]:,.0f} | {res['poly'][2]:.3f} ({res['poly'][1]:.1f}) | {res['quasi'][2]:.3f} | {res['exp'][2]:.3f} ({res['exp'][1]:.3f}) | {best} | {pred['poly']:+.2f} / {pred['quasi']:+.2f} / {pred['exp']:+.2f} |")
table('lrat_lines', 'Core refutation lines after the cone trim (drat-trim backward core, LRAT lines)')
table('res_steps', 'Binary resolution steps in the trimmed refutation')
# cone trim
out.append("\n### Cone trim: solver output before, core after (the shortening)\n")
out.append("| instance | N vars | CaDiCaL lemmas (DRUP lines) | core lines after trim | kept | binary res. steps after trim | reduction: edges before→after (LRAT graph) | lines losing a premise |")
out.append("|---|---|---|---|---|---|---|---|")
for f, g in groups.items():
    for N in sorted(g):
        rs = g[N]
        a = statistics.fmean(r['drup_lines'] for r in rs); b = statistics.fmean(r['lrat_lines'] for r in rs)
        rs2 = [r for r in rs if 'lrat_edges' in r]
        e = (f"{statistics.fmean(r['lrat_edges'] for r in rs2):,.0f}→{statistics.fmean(r['lrat_edges_red'] for r in rs2):,.0f}" if rs2 else "not computed (>60k nodes)")
        lp = (f"{statistics.fmean(r['lrat_lost_premise'] for r in rs2):,.0f} of {statistics.fmean(r['lrat_derived'] for r in rs2):,.0f}" if rs2 else "")
        out.append(f"| {f}, {len(rs)} inst. | {N} | {a:,.0f} | {b:,.0f} | {100*b/a:.0f}% | {statistics.fmean(r['res_steps'] for r in rs):,.0f} | {e} | {lp} |")
# aggregate reduction ratios
rs2 = [r for r in rows if 'lrat_edges' in r]
out.append(f"\nAggregate over {len(rs2)} instances with the reduction computed: nodes before = nodes after in every one: {all(r['lrat_nodes']==r['lrat_nodes_red'] for r in rs2)}; "
           f"LRAT edges kept after reduction: median {statistics.median(r['lrat_edges_red']/r['lrat_edges'] for r in rs2):.2f}, range {min(r['lrat_edges_red']/r['lrat_edges'] for r in rs2):.2f}–{max(r['lrat_edges_red']/r['lrat_edges'] for r in rs2):.2f}.")
rb = [r for r in rows if 'bin_edges' in r]
out.append(f"Binary-resolution graph: edges kept median {statistics.median(r['bin_edges_red']/r['bin_edges'] for r in rb):.2f}; instances where the reduced graph is no longer a valid refutation (some line lost a premise): {sum(1 for r in rb if r['bin_lost_premise']>0)} of {len(rb)}.")
out.append(f"All proofs verified by drat-trim and lrat-check: {all(r['drat_trim_ok'] and r['lrat_check_ok'] for r in rows)} ({len(rows)} instances).")
open('fits.md', 'w').write("\n".join(out) + "\n"); print("\n".join(out))
