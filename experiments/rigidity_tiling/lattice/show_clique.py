import sys, itertools, networkx as nx
sys.argv = ["x", "2"]
from packing import simplex
def best(s, jmax):
    D = simplex(s); base = set(D) | {tuple(-v for v in p) for p in D}
    C = set(base)
    for j in range(1, jmax + 1): C |= {tuple(v * 2 ** j for v in p) for p in base}
    V = sorted(C | {tuple([0] * s)}); z = V.index(tuple([0] * s))
    G = nx.Graph(); G.add_nodes_from(range(len(V)))
    for a, b in itertools.combinations(range(len(V)), 2):
        if tuple(x - y for x, y in zip(V[a], V[b])) in C: G.add_edge(a, b)
    H = G.subgraph(list(G.neighbors(z)))
    c = max(nx.find_cliques(H), key=len)
    return sorted([V[i] for i in c] + [V[z]])
for s in (3, 4, 5):
    B = best(s, 3)
    print(f"s={s} |B|={len(B)}")
    for b in B: print("   ", b)
