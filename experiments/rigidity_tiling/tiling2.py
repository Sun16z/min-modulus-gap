import itertools, collections
from math import gcd
src=open('' + __import__('os').path.join(__import__('os').path.dirname(__file__), 'subsum.py') + '').read().split("for s in [3,4,5]")[0]
exec(src)
def sums(A,M):
    c=collections.Counter()
    for k in range(len(A)+1):
        for S in itertools.combinations(A,k): c[sum(S)%M]+=1
    return c
# (B) near-tilings of Z_{2^s-1} == signed dilations of binary?
for s in [3,4,5]:
    M=2**s-1
    signed={frozenset((u*sg*2**i)%M for i,sg in enumerate(sgn)) for u in range(1,M) if gcd(u,M)==1 for sgn in itertools.product([1,-1],repeat=s)}
    near={frozenset(A) for A in itertools.combinations(range(M),s) if len(sums(A,M))==M}
    print(f"s={s}: near-tilings == signed binary dilations: {near==signed} ({len(near)} sets)")
# even case: valid half-turn-free (m+1)-sets mod 2(2^m-1): subset-sum structure of best translate
for m in [3,5]:
    M=2*(2**m-1); s=m+1; prof=collections.Counter()
    for rest in itertools.combinations(range(1,M),s-1):
        A=(0,)+rest
        if any((x-y)%M==M//2 for x in A for y in A if x!=y): continue
        if not valid(A,M): continue
        best=max(len(sums(tuple((a+t)%M for a in A),M)) for t in range(M))
        par=sorted([sum(1 for a in A if (a+t)%2==0) for t in (0,1)])
        prof[(best,tuple(par))]+=1
    print(f"even m={m} M={M}: (max residues covered by a translate, parity class sizes) -> {dict(prof)}  [M={M}]")
