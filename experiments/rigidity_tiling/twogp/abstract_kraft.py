"""Abstract version of direction (A): families of disjoint pairs (T, S) on an n-set with
|T| >= 1, |S| <= |T|, Δ = |T| - |S|, pairwise satisfying
  L1: Δ1 <= Δ2 => S1 ∩ T2 ≠ ∅ (and symmetrically),  L2: |Δ1 - Δ2| <= 1 => both intersections ≠ ∅.
Maximise K = Σ 2^(-|T|-|S|) (max-weight clique).  For odd moduli also forbid a swapped pair (T,S), (S,T),
which would give 4x = 0."""
import itertools, sys, networkx as nx
def run(n, odd=True):
    U = range(n); verts = []
    for code in itertools.product(range(3), repeat=n):
        T = frozenset(i for i in U if code[i] == 1); S = frozenset(i for i in U if code[i] == 2)
        if T and len(S) <= len(T): verts.append((T, S))
    def ok(r1, r2):
        (T1, S1), (T2, S2) = r1, r2
        d1, d2 = len(T1) - len(S1), len(T2) - len(S2)
        if d1 <= d2 and not (S1 & T2): return False
        if d2 <= d1 and not (S2 & T1): return False
        if abs(d1 - d2) <= 1 and not ((S1 & T2) and (T1 & S2)): return False
        if odd and T1 == S2 and S1 == T2: return False  # (T,S) and (S,T) together give 4x = 0
        return True
    G = nx.Graph()
    W = 2 ** (2 * n)
    for i, v in enumerate(verts): G.add_node(i, weight=W >> (len(v[0]) + len(v[1])))
    for i, j in itertools.combinations(range(len(verts)), 2):
        if ok(verts[i], verts[j]): G.add_edge(i, j)
    clique, w = nx.max_weight_clique(G, weight="weight")
    fam = sorted(((sorted(verts[i][0]), sorted(verts[i][1])) for i in clique), key=lambda r: (len(r[0]) + len(r[1]), r))
    return w / W, fam
for n in range(2, int(sys.argv[1]) + 1):
    K, fam = run(n)
    print(f"n={n}: max K = {K:.4f}  family: {fam}", flush=True)
