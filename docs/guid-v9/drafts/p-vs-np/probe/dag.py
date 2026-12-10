"""Refutation DAG from LRAT, cone, transitive reduction (bitset), and the reachability-vs-validity check.

Node numbering follows the Lean `Earlier` convention: every edge points to a smaller index (premise < conclusion)."""

def parse_lrat(path, n_input):
    """Return derived steps as list of (id, lits, hints) in file order; deletions ignored."""
    steps = []
    with open(path) as fh:
        for line in fh:
            t = line.split()
            if not t or t[1] == 'd': continue
            cid = int(t[0]); k = t.index('0', 1)
            lits = [int(x) for x in t[1:k]]
            hints = [int(x) for x in t[k + 1:-1]]
            steps.append((cid, lits, hints))
    return steps

def build(steps):
    """Nodes: every input clause referenced plus every derived clause; edges conclusion -> premise. Returns (succ, sink)."""
    ids = set()
    for cid, _, h in steps:
        ids.add(cid); ids.update(abs(x) for x in h)
    order = sorted(ids)  # LRAT ids increase along the proof, inputs first: a topological order
    pos = {c: i for i, c in enumerate(order)}
    succ = [[] for _ in order]
    for cid, _, h in steps:
        succ[pos[cid]] = sorted({pos[abs(x)] for x in h})
    sink = None
    for cid, lits, _ in steps:
        if not lits: sink = pos[cid]
    return succ, sink, order

def binary_expand(steps, n_input_ids):
    """Expand each LRAT RUP chain with m hints into m-1 binary resolution nodes (linear chain)."""
    succ = {}
    nxt = [max([c for c, _, _ in steps] + [0]) + 1]
    alias = {}
    def node(x): return alias.get(x, x)
    sink = None
    for cid, lits, h in steps:
        h = [node(abs(x)) for x in h]
        if len(h) == 1:
            alias[cid] = h[0]; cur = h[0]
        else:
            cur = h[-1]
            for k in range(len(h) - 2, -1, -1):
                new = cid if k == 0 else ('t', cid, k)
                succ[new] = [cur, h[k]]; cur = new
            alias[cid] = cid
        if not lits: sink = node(cid)
    # number in a topological order: inputs (never in succ) first, then by creation
    allnodes = set(succ)
    for v in list(succ.values()):
        allnodes.update(v)
    created = list(succ.keys())
    inputs = sorted(n for n in allnodes if n not in succ)
    order = inputs + created
    pos = {c: i for i, c in enumerate(order)}
    S = [[] for _ in order]
    for c, ps in succ.items():
        S[pos[c]] = sorted({pos[p] for p in ps})
    return S, pos[sink], order

def cone(succ, sink):
    keep = [False] * len(succ); st = [sink]; keep[sink] = True
    while st:
        x = st.pop()
        for y in succ[x]:
            if not keep[y]: keep[y] = True; st.append(y)
    return keep

def reach_bits(succ):
    """reach[i] = bitset of nodes reachable from i by >= 1 edge (indices decrease along edges)."""
    R = [0] * len(succ)
    for i, ps in enumerate(succ):
        r = 0
        for p in ps:
            assert p < i, "not in Earlier order"
            r |= (1 << p) | R[p]
        R[i] = r
    return R

def transitive_reduction(succ):
    """Same rule as IM `redundant`/`reduce`: drop i->j when some other used l reaches j."""
    R = reach_bits(succ)
    red = []
    for i, ps in enumerate(succ):
        keep = [j for j in ps if not any((R[l] >> j) & 1 for l in ps if l != j)]
        red.append(keep)
    return red

def stats(succ, sink):
    keep = cone(succ, sink)
    sub = [ps if keep[i] else [] for i, ps in enumerate(succ)]
    nodes = sum(keep); E = sum(len(ps) for ps in sub)
    red = transitive_reduction(sub)
    Er = sum(len(ps) for ps in red)
    # validity: a derived node of a resolution DAG needs all its premises; count derived nodes that lost one
    lost = sum(1 for i in range(len(sub)) if keep[i] and len(red[i]) < len(sub[i]))
    derived = sum(1 for i in range(len(sub)) if keep[i] and sub[i])
    return dict(nodes=nodes, derived=derived, edges=E, edges_red=Er, nodes_red=nodes, lost_premise=lost)
