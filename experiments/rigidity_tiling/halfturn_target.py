# For half-turn-free valid B mod 2M (M odd), study T1 = size-n multisets with sum = sum(B) + M
# ("half-turn target"). Question: how do T1 multisets move units between parity classes?
import itertools, collections
src=open('' + __import__('os').path.join(__import__('os').path.dirname(__file__), 'subsum.py') + '').read().split("for s in [3,4,5]")[0]
exec(src)
def multisets(A,n):
    return itertools.combinations_with_replacement(A,n)
for (n,N) in [(4,14),(4,20),(5,40),(6,62)]:
    M=N//2; stats=collections.Counter(); cnt=0
    for rest in itertools.combinations(range(1,N),n-1):
        A=(0,)+rest
        if any((x-y)%N==M for x in A for y in A if x!=y): continue
        if not valid(A,N): continue
        ev=sum(1 for a in A if a%2==0); od=n-ev
        if min(ev,od)<2 and N==20: continue
        target=(sum(A)+M)%N
        t1=[ms for ms in multisets(A,n) if sum(ms)%N==target]
        transfers=sorted(set(sum(1 for x in ms if x%2==1)-od for ms in t1))
        stats[(min(ev,od),len(t1),tuple(transfers))]+=1; cnt+=1
        if cnt>400: break
    print(n,N,dict(list(stats.items())[:8]))
