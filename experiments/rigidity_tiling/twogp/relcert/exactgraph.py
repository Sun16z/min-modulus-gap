from solve_w import *

def make_graph(s):
    Z=s.Z;N=len(Z);idx={z:i for i,z in enumerate(Z)}
    perms=[p+q for p in it.permutations(range(3)) for q in it.permutations(range(3,3+s.n))]
    maps=[[idx[canonical(tuple(z[j] for j in p))] for z in Z] for p in perms]
    checked=[0]*N;adj=[0]*N;cnt=0;t=time.monotonic()
    for i in range(N):
        for j in range(i):
            if checked[i]>>j&1:continue
            good=not quick_conflict(Z[i],Z[j]) and s.oracle([i,j]);cnt+=1
            for mp in maps:
                a,b=mp[i],mp[j];checked[a]|=1<<b;checked[b]|=1<<a
                if good:adj[a]|=1<<b;adj[b]|=1<<a
    print('exactgraph',s.n,cnt,sum(x.bit_count() for x in adj)//2,time.monotonic()-t,flush=True)
    return adj
