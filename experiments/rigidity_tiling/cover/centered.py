# Check: at M = 2^s - 1, after translating a valid set so its sum is 0 (when s is invertible mod M),
# do the subset sums cover Z/M?  Uses the valid sets listed by an exhaustive enumeration.
import itertools, math
def valid(A,M):
    s=len(A); T=sum(A)%M
    w=[[0]*M for _ in range(s+1)]; w[0][0]=1
    for a in A:
        for c in range(1,s+1):
            for r in range(M):
                v=w[c][r]+w[c-1][(r-a)%M]; w[c][r]=min(v,2)
    return w[s][T]==1
for s in (5,):
    M=2**s-1; inv=pow(s,-1,M); ok=bad=0
    for rest in itertools.combinations(range(1,M),s-1):
        A=(0,)+rest
        if not valid(A,M): continue
        t=(-sum(A)*inv)%M; B=[(a+t)%M for a in A]
        sums={sum(S)%M for k in range(s+1) for S in itertools.combinations(B,k)}
        ok+= len(sums)==M; bad+= len(sums)!=M
    print(f"s={s} M={M}: centered valid sets covering {ok}, not covering {bad}")
