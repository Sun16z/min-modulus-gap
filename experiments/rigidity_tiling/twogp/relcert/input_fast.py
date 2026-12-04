from solve_w import *
from exactgraph import make_graph
import sys
n=int(sys.argv[1]);s=Solver(n);Z,W=s.Z,s.W;K=len(Z);adj=make_graph(s);order=sorted(range(K),key=lambda i:(-W[i],-adj[i].bit_count(),i));pos={i:j for j,i in enumerate(order)};idx={z:i for i,z in enumerate(Z)};perms=[p+q for p in it.permutations(range(3)) for q in it.permutations(range(3,3+n))];rep=[min((idx[canonical(tuple(Z[i][j] for j in p))] for p in perms),key=pos.get) for i in range(K)]
A={1:[0,1,3,10],2:[0,1,3,7,27],3:[0,1,3,7,15,59],4:[1,2,4,8,16,32,64]}[n];M={1:15,2:39,3:87,4:127}[n];best=[];B=None
for t in it.combinations(A,3):
    a=list(t)+[x for x in A if x not in t];ids=[i for i,z in enumerate(Z) if sum(x*y for x,y in zip(a,z))%M==0]
    if sum(W[i] for i in ids)>sum(W[i] for i in best):best=ids;B=a
if n==4:
    # lift cyclic s=5 witness by direct product with a large coprime modulus; two new elements 1,8 in second factor
    M2=39*101;A2=[101*x for x in [1,7,27,0,3]]+[39,39*8];a=A2;ids=[i for i,z in enumerate(Z) if sum(x*y for x,y in zip(a,z))%M2==0]
    if sum(W[i] for i in ids)>sum(W[i] for i in best):best=ids;B=a;M=M2
assert s.oracle(best);print('initial',n,sum(W[i] for i in best),B,M)
with open(f'input{n}.txt','w') as f:
    def line(*a):print(*a,file=f)
    line(n,K)
    for z,w in zip(Z,W):line(w,*z[:-1])
    line(len(s.D))
    for v in s.D:line(*v)
    for a in adj:line(*(int(a>>i&1) for i in range(K)))
    line(len(best),*best);line(*order);line(*rep);line(len(perms))
    for p in perms:line(*(idx[canonical(tuple(z[j] for j in p))] for z in Z))
