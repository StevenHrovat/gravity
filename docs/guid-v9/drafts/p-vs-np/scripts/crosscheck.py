"""Break test by random testing: IM `reduce`, the proved `fastReduce`, probe/dag.py and networkx on random DAGs.
Writes scripts/CrossCheckGen.lean, runs it, compares. Output: probe/crosscheck.txt"""
import random, subprocess, sys, os, json
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'probe'))
import dag as D
import networkx as nx
rng = random.Random(20261205)
cases = []
for t in range(400):
    k = rng.randint(1, 11); p = rng.choice([0.15, 0.3, 0.5, 0.8])
    E = [(i, j) for i in range(k) for j in range(i) if rng.random() < p]
    cases.append((k, E))
lines = ["import V9PNP.Optimizer2", "open ArsenalCore.Matrix V9PNP.Opt",
         "def tab (E : List (Nat × Nat)) : Table := fun i j => E.contains (i, j)",
         "def cases : List (Nat × List (Nat × Nat)) := ["]
lines.append(",\n".join(f"({k}, {E})".replace("(", "(").replace("[", "[") for k, E in cases) + "]")
lines.append("""#eval show IO Unit from do
  for (k, E) in cases do
    let A := tab E
    let R := (List.range k).flatMap fun i => ((List.range k).filter fun j => reduce k A i j).map fun j => (i, j)
    let F := (List.range k).flatMap fun i => ((List.range k).filter fun j => fastReduce k A i j).map fun j => (i, j)
    IO.println s!"{R}|{F}"
""")
open(os.path.join(os.path.dirname(__file__), 'CrossCheckGen.lean'), 'w').write("\n".join(lines))
env = dict(os.environ); env['PATH'] = os.path.expanduser('~/.elan/bin') + ':' + env['PATH']
out = subprocess.run(['lake', 'env', 'lean', 'scripts/CrossCheckGen.lean'], capture_output=True, text=True, env=env,
                     cwd=os.path.join(os.path.dirname(__file__), '..')).stdout.strip().splitlines()
assert len(out) == len(cases), (len(out), out[:3])
bad = 0
parse = lambda s: sorted(tuple(map(int, x.strip('() ').split(','))) for x in s.strip('[]').split('),') if x.strip())
for (k, E), line in zip(cases, out):
    lr, lf = line.split('|')
    lr, lf = parse(lr), parse(lf)
    succ = [[] for _ in range(k)]
    for i, j in E: succ[i].append(j)
    py = sorted((i, j) for i, ps in enumerate(D.transitive_reduction(succ)) for j in ps)
    G = nx.DiGraph(); G.add_nodes_from(range(k)); G.add_edges_from(E)
    nxr = sorted(nx.transitive_reduction(G).edges())
    if not (lr == lf == py == nxr): bad += 1; print("DISAGREE", k, E, lr, lf, py, nxr)
msg = f"{len(cases)} random DAGs (k <= 11 parts): IM reduce, fastReduce, probe/dag.py, networkx agree on {len(cases) - bad}; disagreements {bad}"
print(msg); open(os.path.join(os.path.dirname(__file__), '..', 'probe', 'crosscheck.txt'), 'w').write(msg + "\n")
