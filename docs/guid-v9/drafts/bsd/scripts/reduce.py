#!/usr/bin/env python3
"""Transitive reduction of dag/edges.tsv, following IM's ArsenalCore/Optimizer.lean:
redundant(i, j) := exists l with A(i, l) and close(l, j)   (close = reachable by a path of length >= 1)
reduce(i, j)    := A(i, j) and not redundant(i, j).
An edge i -> j means: the statement or proof of i mentions j directly.
A redundant edge is a direct mention that is also implied by a longer chain i -> l -> ... -> j."""
import collections, json, sys
E = [tuple(l.rstrip('\n').split('\t')) for l in open('dag/edges.tsv') if l.strip()]
nodes = {}
for l in open('dag/nodes.tsv'):
    if l.strip():
        n, k, m = l.rstrip('\n').split('\t'); nodes[n] = (k, m)
A = collections.defaultdict(set)
for a, b in E: A[a].add(b)
# acyclicity (Lean's environment is well-founded, so this must hold)
order, state = [], {}
def dfs(u):
    state[u] = 1
    for v in A[u]:
        if state.get(v) == 1: sys.exit(f"cycle at {u}->{v}")
        if v not in state: dfs(v)
    state[u] = 2; order.append(u)
sys.setrecursionlimit(100000)
for u in list(nodes): 
    if u not in state: dfs(u)
close = {}
for u in order:  # children first
    s = set()
    for v in A[u]: s.add(v); s |= close[v]
    close[u] = s
red = sorted((i, j) for i in A for j in A[i] if any(j in close[l] for l in A[i] if l != j))
keep = sorted((i, j) for i in A for j in A[i] if (i, j) not in set(red))
with open('dag/reduced-edges.tsv', 'w') as f:
    f.write(''.join(f"{i}\t{j}\n" for i, j in keep))
with open('dag/redundant-edges.tsv', 'w') as f:
    for i, j in red:
        via = next(l for l in sorted(A[i]) if l != j and j in close[l])
        f.write(f"{i}\t{j}\tvia\t{via}\n")
try:
    import networkx as nx
    G = nx.DiGraph(E); G.add_nodes_from(nodes)
    R = nx.transitive_reduction(G)
    assert set(R.edges()) == set(keep), "networkx disagrees"
    check = "networkx.transitive_reduction agrees"
except ImportError:
    check = "networkx not installed; Optimizer-style computation only"
print(json.dumps({"nodes": len(nodes), "edges": len(E), "redundant": len(red), "reduced": len(keep), "check": check}))
