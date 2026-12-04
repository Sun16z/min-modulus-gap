import sys, itertools, time, networkx as nx
sys.argv = ["x", "2"]
from packing import simplex
s = int(sys.argv[1]) if len(sys.argv) > 1 else 6
s = 6
for jmax in (2, 3):
    t0 = time.time()
    D = simplex(s); base = set(D) | {tuple(-v for v in p) for p in D}
    C = set(base)
    for j in range(1, jmax + 1): C |= {tuple(v * 2 ** j for v in p) for p in base}
    Cl = list(C)
    zero = tuple([0] * s)
    nb = [v for v in Cl if v != zero]
    idx = {v: i for i, v in enumerate(nb)}
    G = nx.Graph(); G.add_nodes_from(range(len(nb)))
    for a in range(len(nb)):
        va = nb[a]
        for d in Cl:
            w = tuple(x - y for x, y in zip(va, d))
            k = idx.get(w)
            if k is not None and k > a: G.add_edge(a, k)
    c, w = nx.max_weight_clique(G, weight=None)
    print(f"s={s} jmax={jmax}: |C|={len(C)} edges={G.number_of_edges()} max |B|={len(c) + 1} "
          f"(2^(s-1)={2**(s-1)}, 1.5*2^(s-1)={3*2**(s-2)}, 2^s-1={2**s-1})  {time.time()-t0:.0f}s", flush=True)
