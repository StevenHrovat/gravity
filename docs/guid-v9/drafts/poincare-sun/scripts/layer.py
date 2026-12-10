#!/usr/bin/env python3
"""Theorem layer: contract the compiler-generated structure machinery (rec, casesOn, noConfusion, mk, inj, sizeOf,
projections of structures) and keep theorems and hand-written definitions. Writes dag/layer-edges.tsv, then runs the same
Optimizer-style reduction, writing dag/layer-reduced.tsv, dag/layer-redundant.tsv and dag/CHAIN.md."""
import collections, sys
sys.setrecursionlimit(100000)
nodes = {}
for l in open('dag/nodes.tsv'):
    if l.strip():
        n, k, m = l.rstrip('\n').split('\t'); nodes[n] = (k, m)
E = [tuple(l.rstrip('\n').split('\t')) for l in open('dag/edges.tsv') if l.strip()]
GEN = {'rec','recOn','casesOn','noConfusion','noConfusionType','inj','injEq','sizeOf_spec','mk','ctorIdx','ext','ext_iff'}
structs = {n for n,(k,_) in nodes.items() if k == 'inductive'}
def generated(n):
    last = n.split('.')[-1]
    parent = n.rsplit('.',1)[0]
    if last in GEN or nodes[n][0] in ('rec','ctor'): return True
    if parent in structs and nodes[n][0] == 'def': return True        # projection of a structure
    if parent.rsplit('.',1)[0] in structs and parent.split('.')[-1] == 'mk': return True
    return False
keepN = {n for n in nodes if not generated(n)}
A = collections.defaultdict(set)
for a,b in E: A[a].add(b)
memo = {}
def visible(n, stack=()):
    """visible project nodes reached from n through generated nodes only"""
    out = set()
    for v in A[n]:
        if v in keepN: out.add(v)
        elif v not in stack: out |= visible(v, stack + (v,))
    return out
L = {n: visible(n) - {n} for n in keepN}
LE = sorted((a,b) for a in L for b in L[a])
open('dag/layer-edges.tsv','w').write(''.join(f"{a}\t{b}\n" for a,b in LE))
order, state = [], {}
def dfs(u):
    state[u] = 1
    for v in L[u]:
        if state.get(v) == 1: sys.exit(f"cycle {u}->{v}")
        if v not in state: dfs(v)
    state[u] = 2; order.append(u)
for u in sorted(keepN):
    if u not in state: dfs(u)
close = {}
for u in order:
    s = set()
    for v in L[u]: s.add(v); s |= close[v]
    close[u] = s
red = sorted((i,j) for i in L for j in L[i] if any(j in close[l] for l in L[i] if l != j))
rs = set(red)
keep = [e for e in LE if e not in rs]
open('dag/layer-reduced.tsv','w').write(''.join(f"{a}\t{b}\n" for a,b in keep))
with open('dag/layer-redundant.tsv','w') as f:
    for i,j in red:
        via = next(l for l in sorted(L[i]) if l != j and j in close[l]); f.write(f"{i}\t{j}\tvia\t{via}\n")
try:
    import networkx as nx
    G = nx.DiGraph(LE); G.add_nodes_from(keepN)
    assert set(nx.transitive_reduction(G).edges()) == set(keep); chk = "networkx agrees"
except ImportError: chk = "networkx not available"
v9 = [e for e in red if e[0].startswith('V9POINCARE.')]
with open('dag/CHAIN.md','w') as f:
    f.write("# Dependency chain of the GUID v9 Poincare-SU(N) project (theorem layer)\n\n")
    f.write(f"Nodes: {len(keepN)} (theorems and hand-written definitions reachable from `V9POINCARE`, compiler-generated structure "
            f"machinery contracted). Direct edges: {len(LE)}. After transitive reduction: {len(keep)}. Edges implied by a longer "
            f"path: {len(red)} ({chk}).\n\n")
    f.write("An edge `a -> b` means the statement or proof of `a` mentions `b` directly. A redundant edge is a direct mention also "
            "reached through a longer chain; it is a candidate shortcut to inspect, not proof that the mention can be deleted "
            "(the longer chain may pass through statements that do not supply what the direct mention supplies).\n\n")
    f.write("## Reduced chain (every edge not implied by a longer path)\n\n```\n")
    for a,b in keep: f.write(f"{a} -> {b}\n")
    f.write("```\n\n## Redundant direct edges starting in V9POINCARE\n\n| from | to | implied via |\n|---|---|---|\n")
    for i,j in v9:
        via = next(l for l in sorted(L[i]) if l != j and j in close[l]); f.write(f"| `{i}` | `{j}` | `{via}` |\n")
    f.write(f"\nAll {len(red)} redundant edges (including the copied D6 modules): `dag/layer-redundant.tsv`.\n")
print(len(keepN), len(LE), len(keep), len(red), len(v9), chk)
