import itertools as it, math, time, json, argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

def canonical(z):
    return z if next(x for x in z if x)!=-abs(next(x for x in z if x)) else tuple(-x for x in z)
def forbidden(z):
    return any(z) and (min(z)>=-1 or max(z)<=1)
def primitive2(z):
    while any(z) and all(x%2==0 for x in z): z=tuple(x//2 for x in z)
    return z

def candidates(n):
    D=defaultdict(int)
    for a in range(3):
        b,c=[i for i in range(3) if i!=a]
        for p,q,h in [(2,-1,5),(-1,2,5),(2,-2,4),(2,0,2),(0,2,2),(2,1,1),(1,2,1)]:
            for u in it.product((-1,0,1),repeat=n):
                v=[0]*3;v[b]=-p;v[c]=-q;v[a]=p+q-sum(u);z=tuple(v)+u
                if forbidden(primitive2(z)):continue
                D[canonical(z)]+=h*2**(n-sum(x!=0 for x in u))
    return list(D),list(D.values())

def delta(s):
    def comp(n,k):
        if k==1:yield (n,);return
        for i in range(n+1):
            for v in comp(n-i,k-1):yield (i,)+v
    return np.array([tuple(x-1 for x in v[:-1]) for v in comp(s,s) if any(x!=1 for x in v)],dtype=np.int64)

def quick_conflict(a,b):
    return any(forbidden(primitive2(tuple(x+sign*y for x,y in zip(a,b)))) for sign in (-1,1))

if __name__=='__main__':
    for n in range(1,5):
        z,w=candidates(n);print(n,len(z),sum(w),max(w),len(delta(n+3)),flush=True)

# Column HNF in the basis e_i-e_last of the zero-sum lattice.
def sat_hnf(rows,d):
    if not rows:return ()
    H=hermite_normal_form(Matrix([list(x[:d]) for x in rows]).T)
    while True:
        piv={}; dep=0
        for j in range(H.cols):
            mask=sum((int(H[i,j])%2)<<i for i in range(d)); combo=1<<j
            while mask:
                p=mask.bit_length()-1
                if p not in piv:piv[p]=(mask,combo);break
                a,b=piv[p];mask^=a;combo^=b
            if not mask:dep=combo;break
        if not dep:break
        c=Matrix([sum(int(H[i,j]) for j in range(H.cols) if dep>>j&1)//2 for i in range(d)])
        H=hermite_normal_form(H.row_join(c))
    return tuple(tuple(int(H[i,j]) for i in range(d)) for j in range(H.cols))

def contains_many(H,V):
    # HNF entries tiny in this experiment; object integers keep exact arithmetic.
    V=V.copy()
    for col in H[::-1]:
        p=max(i for i,x in enumerate(col) if x); a=col[p]
        V=V[V[:,p]%a==0]
        if not len(V):return np.zeros(0,dtype=bool)
        V=V-(V[:,p]//a)[:,None]*np.array(col,dtype=V.dtype)
    return np.all(V==0,axis=1)

class Solver:
    def __init__(self,n):
        self.n=n;self.d=n+2;self.Z,self.W=candidates(n);self.D=delta(n+3).astype(object);self.cuts=[];self.stats=defaultdict(int);self.t0=time.monotonic()
        self.good= lru_cache(maxsize=200000)(self._good)
    def _good(self,H):return not any(contains_many(H,self.D))
    def oracle(self,ids):return self.good(sat_hnf([self.Z[i] for i in ids],self.d))
    def mincut(self,ids):
        ids=list(ids)
        for i in ids.copy():
            test=[j for j in ids if j!=i]
            if not self.oracle(test):ids=test
        return tuple(sorted(ids))
    def graph(self,exact=False):
        k=len(self.Z);adj=[0]*k
        for i in range(k):
            for j in range(i):
                if quick_conflict(self.Z[i],self.Z[j]) or (exact and not self.oracle([i,j])):continue
                adj[i]|=1<<j;adj[j]|=1<<i
        return adj
    def milp(self,seconds=20):
        from scipy.optimize import milp,Bounds,LinearConstraint
        from scipy.sparse import coo_matrix
        k=len(self.Z);adj=self.graph();cuts=[(i,j) for i in range(k) for j in range(i) if not(adj[i]>>j&1)];best=None
        for itr in range(10000):
            left=seconds-(time.monotonic()-self.t0)
            if left<=0:break
            rr=[];cc=[]
            for i,cut in enumerate(cuts):rr.extend([i]*len(cut));cc.extend(cut)
            mat=coo_matrix((np.ones(len(rr)),(rr,cc)),shape=(len(cuts),k)).tocsc()
            r=milp(-np.array(self.W,dtype=float),integrality=np.ones(k),bounds=Bounds(0,1),constraints=LinearConstraint(mat,-np.inf,[len(c)-1 for c in cuts]),options={'time_limit':max(0.1,left),'mip_rel_gap':0})
            if r.x is None:break
            ids=[i for i,x in enumerate(r.x) if x>0.5];val=sum(self.W[i] for i in ids);good=self.oracle(ids)
            print('milp',self.n,itr,len(cuts),val,r.mip_dual_bound,good,flush=True)
            if good:
                best=ids
                if r.status==0:break
                else:break
            cut=self.mincut(ids);cuts.append(cut);self.cuts.append(cut)
        return best,adj

    def clique(self,adj,initial=None,limit=30):
        # Exact integer-weight branch and bound. Every bound is a partition into independent color classes.
        W=self.W;Z=self.Z;K=len(Z);best=initial or [];bv=sum(W[i] for i in best);nodes=0;closed=True;start=time.monotonic();cutset=set(self.cuts)
        # order heavy first; group independent vertices greedily. Bound with max weight per color.
        order=sorted(range(K),key=lambda i:(W[i],adj[i].bit_count()),reverse=True)
        def bits(P):
            while P:
                low=P&-P;yield low.bit_length()-1;P^=low
        def color(P):
            classes=[];maxs=[];cs=[];bounds=[];b=0
            # greedily pack vertices into independent classes, weight descending
            for i in order:
                if not(P>>i&1):continue
                for j,mask in enumerate(classes):
                    if not(mask&adj[i]):classes[j]|=1<<i;break
                else:classes.append(1<<i);maxs.append(W[i])
            for mask,mx in zip(classes,maxs):
                b+=mx
                for i in bits(mask):cs.append(i);bounds.append(b)
            return cs,bounds
        def rec(P,ids,v,H):
            nonlocal best,bv,nodes,closed
            nodes+=1
            if nodes%128==0 and time.monotonic()-start>limit:closed=False;return
            if v>bv:bv=v;best=ids[:];print('best',self.n,bv,ids,'nodes',nodes,flush=True)
            cs,bs=color(P)
            for i,b in zip(reversed(cs),reversed(bs)):
                if not closed or v+b<=bv:return
                if not(P>>i&1):continue
                P^=1<<i
                # exact closure oracle before branching
                h=sat_hnf(list(H)+[Z[i]],self.d)
                if not self.good(h):
                    # minimal cut recorded; exact proof search itself also excludes the branch
                    self.stats['infeasible']+=1
                    continue
                rec(P&adj[i],ids+[i],v+W[i],h)
        rec((1<<K)-1,[],0,())
        print('done',self.n,bv,closed,nodes,self.stats, time.monotonic()-start,flush=True)
        return best,closed,nodes
