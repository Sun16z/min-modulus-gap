def cube(W,M):
 B={0:0}
 for a in W:
  Q={(x+a)%M:r+1 for x,r in B.items()}
  if Q.keys()&B.keys():return None
  B.update(Q)
 return B
def check(W,M):
 B=cube(W,M)
 if not B:return False
 X=sorted(B)
 return all((v-u)%M>=2+abs(B[u]-B[v]) for u,v in zip(X,X[1:]+X[:1]))
def stats(W,M):
 B=cube(W,M);w=len(W)
 assert check(W,M)
 G=[min(r+min((t-x)%M,(x-t)%M) for x,r in B.items()) for t in range(M)]
 budget=2*sum(G)-w*M-2*(M-len(B))
 prev=G;ans=[]
 for i in range(w+2):
  cur=[min(prev[t],1+min(prev[(t-a)%M] for a in W)) for t in range(M)]
  low=2*sum(a-b for a,b in zip(G,cur))
  bad=sum(cur[t]+cur[(sum(W)-t)%M]<w+2*(t not in B) for t in range(M))
  ans.append((low,bad))
  if cur==prev:break
  prev=cur
 print(M,W,budget,ans)
for C in ([7,61,69,93,111],[8,60,66,80,95],[8,50,51,110,112]):
 W=[(2*x-1)%127 for x in C]
 print('test',check(W,127))
 if check(W,127):stats(W,127)
for n in (8,9,10):
 M=2**(n-1)-1
 W=[2**i-1 for i in range(2,n-1)]
 stats(W,M)
 for j in range(len(W)):
  for a in range(2,M-1):
   V=W[:j]+W[j+1:]+[a]
   if a!=W[j] and check(V,M):
    B=cube(V,M)
    G=[min(r+min((t-x)%M,(x-t)%M) for x,r in B.items()) for t in range(M)]
    if sum(G[t]-min([G[t]]+[1+G[(t-x)%M] for x in V]) for t in range(M))*2>2*sum(G)-len(V)*M-2*(M-len(B)):
     stats(V,M);break
  else:continue
  break
