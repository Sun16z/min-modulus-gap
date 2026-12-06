"""Finite checks of the Q5 proof. Run with Python 3. No repo imports."""
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction
from math import comb

def relations(C,M):
    for t in combinations_with_replacement(C,len(C)):
        if t!=C and (sum(t)-sum(C))%M==0:
            yield tuple(t.count(i)-1 for i in C)

def full(R):
    return all(any(x==y==-1 for x,y in zip(r,s)) or all(x==-y for x,y in zip(r,s))
               for r,s in combinations(R,2))

for y in (3,6,9,12):
    base={0,y,2*y%15}
    good=[]
    for W in combinations(sorted(set(range(15))-base),2):
        C=tuple(sorted(base|set(W)))
        R=list(relations(C,15))
        if all(r[C.index(0)]<0 or r[C.index(2*y%15)]<0 for r in R):
            assert (W[0]-W[1])%15 in {2*y%15,-2*y%15}
            good.append(C)
    assert len(good)==10
    print('M=15, y=',y,'DU and parallel:',len(good))
assert full(list(relations((0,1,3,6,7),15)))
for p in range(15):
    if p%3==0:continue
    Z={0,3,12}
    P={p,(p+6)%15}
    u=(p+3)%15
    assert {(x+y-t)%15 for x,y,t in product(Z|P,Z|P,(u,2*u))}==set(range(15))
print('Order-15 correction covers all residues.')
for beta,weights,constant,slope in [(1,[4,2,1,2],16,4),(0,[1,0,0,1],4,2)]:
    triangles=[[(0,j),(0,j+1),(1,j+1)] for j in range(3)]+[[(0,0),(1,0),(1,1)]]
    for L,D in product(range(3),range(5)):
        target=constant-2*slope*L-slope*D if beta else constant-slope*(L+D)
        if target<=0:continue
        d=abs(beta+L-D)
        cost=min(Fraction(2**k,comb(k,(k+d)//2)) for k in range(1,101)
                 if k>=d and (k+d)%2==0 and not (beta==1 and L==0 and k==1))
        assert cost*sum(x for x,t in zip(weights,triangles) if (L,D) in t)>=target
print('Both triangular certificates pass (k up to 100; general ratios in Q5.md).')
for C in combinations(range(3,15),2):
    C=(0,1,2)+C
    R=list(relations(C,15))
    if all(r[0]<0 or r[2]<0 for r in R) and not full(R):
        print('Fixed AP DU does not imply full Rule 1:',C)
        for r,s in combinations(R,2):
            if not full([r,s]):
                print(r,s);break
        break
