"""Lattice form of validity.  Let H = {z ∈ Z^s : Σz = 0} and, for a valid s-set A ⊆ G,
L = {z ∈ H : Σ z_i a_i = 0 in G}, a sublattice with H/L ≅ ⟨A − A⟩.  Let
Δ = {z ∈ H : z_i >= -1 for all i} (size-s multisets minus A).  Validity  <=>  L ∩ Δ = {0}.

Packing bound: if B ⊆ H has every difference b - b' in a set C with C ∩ L = {0}, then the
points of B lie in distinct cosets of L, so |G| >= |B|.
 * C0 = Δ ∪ -Δ  (any group).  Inal's 2^(s-1): B = {1_S - |S| e_0 : 0 ∉ S}.
 * If |G| is odd, 2w ∈ L implies w ∈ L, so C1 = ∪_j 2^j (Δ ∪ -Δ) also works.
Max clique (B containing 0, so B ⊆ C) for small s."""
import itertools, sys
import networkx as nx
def simplex(s):
    pts = []
    def rec(i, rem, cur):
        if i == s - 1:
            if rem >= -1: pts.append(tuple(cur + [rem]))
            return
        for v in range(-1, rem + (s - 1 - i) + 1):
            rec(i + 1, rem - v, cur + [v])
    rec(0, 0, [])
    return pts
def run(s, odd, jmax):
    D = simplex(s)
    base = set(D) | {tuple(-v for v in p) for p in D}
    C = set(base)
    if odd:
        for j in range(1, jmax + 1):
            C |= {tuple(v * 2 ** j for v in p) for p in base}
    V = sorted(C | {tuple([0] * s)})
    idx = {v: i for i, v in enumerate(V)}
    G = nx.Graph(); G.add_nodes_from(range(len(V)))
    for a, b in itertools.combinations(range(len(V)), 2):
        d = tuple(x - y for x, y in zip(V[a], V[b]))
        if d in C: G.add_edge(a, b)
    # cliques containing 0
    z = idx[tuple([0] * s)]
    H = G.subgraph(list(G.neighbors(z)))
    best = max((len(c) for c in nx.find_cliques(H)), default=0) + 1
    return len(V), best
for s in range(3, int(sys.argv[1]) + 1):
    n0, b0 = run(s, False, 0)
    n1, b1 = run(s, True, 3)
    print(f"s={s}: any group: |C|={n0} max |B|={b0}   odd (2-saturation, j<=3): |C|={n1} max |B|={b1}   "
          f"2^(s-1)={2**(s-1)} 2^s-1={2**s-1}", flush=True)
