import itertools, collections, sys
def valid(A, M):
    s=len(A); T=sum(A)%M
    # ways[c][r] capped at 2: number of multisets of size c with sum r
    ways=[[0]*M for _ in range(s+1)]; ways[0][0]=1
    for a in A:
        for c in range(1,s+1):
            for r in range(M):
                # add copies of a: ways[c][r] += ways[c-1][r-a] (unbounded knapsack order)
                v=ways[c][r]+ways[c-1][(r-a)%M]
                ways[c][r]=2 if v>2 else v
    return ways[s][T]==1
def subset_profile(A,M):
    cnt=collections.Counter()
    for k in range(len(A)+1):
        for S in itertools.combinations(A,k): cnt[sum(S)%M]+=1
    mult=collections.Counter(cnt.values())
    missing=M-len(cnt)
    return dict(mult), missing
for s in [3,4,5]:
    M=2**s-1; seen=collections.Counter(); ex={}
    for rest in itertools.combinations(range(1,M),s-1):
        A=(0,)+rest
        if valid(A,M):
            prof=subset_profile(A,M); key=(tuple(sorted(prof[0].items())),prof[1])
            seen[key]+=1; ex.setdefault(key,A)
    print(f"s={s} M={M}:")
    for k,v in seen.items(): print("   subset-sum multiplicities",k[0],"missing residues",k[1],"count",v,"example",ex[k])
print("---- best translate ----")
for s in [3,4,5]:
    M=2**s-1; res=collections.Counter(); ex={}
    for rest in itertools.combinations(range(1,M),s-1):
        A=(0,)+rest
        if not valid(A,M): continue
        perfect=[t for t in range(M) if subset_profile(tuple((a+t)%M for a in A),M)==({1:M-1,2:1},0)]
        key=len(perfect)>0
        res[key]+=1; ex.setdefault(key,(A,perfect[:3]))
    print(f"s={s}: perfect-near-tiling translate exists: {dict(res)} examples {ex}")
