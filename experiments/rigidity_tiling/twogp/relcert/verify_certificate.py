"""Independent exact verifier for the branch-wise rational dual certificate.
Each U line is a clique-inequality dual cover: disjoint conflict classes with
coefficient max(weight in class)/2**n. Each X line certifies an infeasible
partial family by an explicit forbidden vector in its 2-saturated lattice.
--minimal additionally verifies inclusion-minimality of all recorded cuts.
"""
from solve_w import *
from exactgraph import make_graph
import sys

def verify(n,path,minimal=False):
    s=Solver(n);Z,W=s.Z,s.W;K=len(Z);adj=make_graph(s);order=sorted(range(K),key=lambda i:(-W[i],-adj[i].bit_count(),i));pos={i:j for j,i in enumerate(order)}
    idx={z:i for i,z in enumerate(Z)};perms=[p+q for p in it.permutations(range(3)) for q in it.permutations(range(3,3+n))]
    maps=[[idx[canonical(tuple(z[j] for j in p))] for z in Z] for p in perms]
    assert all(W[i]==W[mp[i]] for mp in maps for i in range(K))
    rep=[min((mp[i] for mp in maps),key=pos.get) for i in range(K)]
    counts=defaultdict(int)
    @lru_cache(None)
    def witness(cut,w):
        H=sat_hnf([Z[i] for i in cut],s.d)
        assert any(contains_many(H,s.D[w:w+1]))
        if minimal:assert all(s.oracle([j for j in cut if j!=i]) for i in cut)
        return True
    with open(path) as f:
        def row():return next(f).split()
        h=row();assert h[:2]==['TARGET',str(n)];target=int(h[2])
        def rec(P,ids,v):
            counts['nodes']+=1;assert v<=target
            while True:
                a=row();typ=a[0];b=list(map(int,a[1:]));
                if typ=='U':
                    val,bound,k,*data=b;assert val==v;assert v+bound<=target;used=set();total=0;offset=0
                    for _ in range(k):
                        u,l=data[offset:offset+2];cl=data[offset+2:offset+2+l];offset+=2+l
                        assert l>0 and len(set(cl))==l and set(cl)<=P and not(set(cl)&used)
                        assert all(not(adj[i]>>j&1) for i,j in it.combinations(cl,2))
                        assert u==max(W[i] for i in cl);total+=u;used.update(cl)
                    assert offset==len(data) and used==P and bound==total
                    counts['leaves']+=1;return
                i=b[0];assert i in P;P.remove(i)
                if typ=='X':
                    _,w,k,*cut=b;assert k==len(cut)==len(set(cut)) and set(cut)<=set(ids+[i]);assert 0<=w<len(s.D)
                    assert witness(tuple(sorted(cut)),w);counts['cuts']+=1
                elif typ=='B':
                    assert len(b)==1
                    rec({j for j in P if adj[i]>>j&1},ids+[i],v+W[i])
                else:raise ValueError(typ)
        for k,i in enumerate(order):
            if rep[i]!=i:continue
            assert row()==['R',str(i)];rec({j for j in order[k+1:] if adj[i]>>j&1},[i],W[i])
        assert row()==['END',str(counts['nodes']),str(counts['cuts']),str(counts['leaves'])];assert not f.read().strip()
    print('VERIFIED',n,'upper',Fraction(target,2**n),dict(counts),'unique witnesses',witness.cache_info(), 'minimality_checked',minimal,flush=True)
if __name__=='__main__':verify(int(sys.argv[1]),sys.argv[2], '--minimal' in sys.argv)
