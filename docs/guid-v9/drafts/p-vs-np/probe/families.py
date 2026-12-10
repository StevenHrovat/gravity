"""CNF families for the [measured] probe: PHP_n, Tseitin (torus grid, random 3-regular), random 3-CNF near threshold."""
import random, itertools
from pysat.examples.genhard import PHP

def php(n):
    """n+1 pigeons, n holes (pysat genhard.PHP)."""
    f = PHP(n)
    return f.nv, [list(c) for c in f.clauses]

def xor_cnf(vs, parity):
    """CNF of XOR(vs) = parity: forbid every assignment of the wrong parity (2^(d-1) clauses of width d)."""
    out = []
    for bits in itertools.product([0, 1], repeat=len(vs)):
        if sum(bits) % 2 != parity:  # assignment bits (1 = true) is wrong -> clause falsified exactly there
            out.append([(-v if b else v) for v, b in zip(vs, bits)])
    return out

def tseitin(n_vertices, edges, odd_vertex=0):
    """Tseitin formula: one variable per edge, parity at each vertex, total charge odd -> unsatisfiable."""
    inc = {v: [] for v in range(n_vertices)}
    for k, (a, b) in enumerate(edges, start=1):
        inc[a].append(k); inc[b].append(k)
    cls = []
    for v in range(n_vertices):
        cls += xor_cnf(inc[v], 1 if v == odd_vertex else 0)
    return len(edges), cls

def torus(w):
    idx = lambda i, j: (i % w) * w + (j % w)
    E = []
    for i in range(w):
        for j in range(w):
            E.append((idx(i, j), idx(i + 1, j))); E.append((idx(i, j), idx(i, j + 1)))
    return w * w, E

def random_3_regular(n, seed):
    """Configuration model with rejection (no loops, no multi-edges); n even. Connected checked by caller."""
    rng = random.Random(seed)
    while True:
        pts = [v for v in range(n) for _ in range(3)]
        rng.shuffle(pts)
        E = [(pts[2 * k], pts[2 * k + 1]) for k in range(len(pts) // 2)]
        if any(a == b for a, b in E): continue
        if len({frozenset(e) for e in E}) != len(E): continue
        # connectivity
        adj = {v: [] for v in range(n)}
        for a, b in E: adj[a].append(b); adj[b].append(a)
        seen, st = {0}, [0]
        while st:
            x = st.pop()
            for y in adj[x]:
                if y not in seen: seen.add(y); st.append(y)
        if len(seen) == n: return n, E

def random_3cnf(n, ratio, seed):
    rng = random.Random(seed)
    m = round(ratio * n)
    cls = []
    for _ in range(m):
        vs = rng.sample(range(1, n + 1), 3)
        cls.append([v if rng.random() < 0.5 else -v for v in vs])
    return n, cls
