// Conjecture S at n = 8 (M = 127, prime).  Every 8-set has an affine image containing {0,1}.
// DFS over sets {0,1} < x3 < ... < x8, keeping the AP / QUAD relations of the partial set and pruning as soon as two
// of them (not antipodal) have disjoint negative supports (Rule 1 is inherited by supersets).
// At a leaf add the anchored-cube collisions at all 8 anchors; print the sets that survive.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 8
#define MM 127
int n=N,M=MM,h=64,C[N],inC[MM]; long long leaves, surv, nodes;
#define MAXR 6000
signed char R[MAXR][N]; unsigned NM[MAXR]; int nr;
static inline int clash(int i){ for(int j=0;j<i;j++) if(!(NM[i]&NM[j])){ int anti=1; for(int t=0;t<n;t++) if(R[i][t]!=-R[j][t]){anti=0;break;} if(!anti) return 1; } return 0; }
static inline int add(signed char *v){ memcpy(R[nr],v,n); unsigned m=0; for(int i=0;i<n;i++) if(v[i]<0) m|=1u<<i; NM[nr]=m; nr++; return clash(nr-1); }
// add relations involving the newest element index k (elements 0..k present); return 1 if killed
int newrel(int k){ signed char v[N]; 
  for(int i=0;i<k;i++){ // AP with k as endpoint: midpoint of (i,k); or k as midpoint of (i,j)
    int y=inC[(C[i]+C[k])*h%M]; if(y>=0&&y<=k){ memset(v,0,n); v[y]=2; v[i]=v[k]=-1; if(add(v)) return 1; }
    for(int j=i+1;j<k;j++) if((C[i]+C[j])%M==(2*C[k])%M){ memset(v,0,n); v[k]=2; v[i]=v[j]=-1; if(add(v)) return 1; } }
  for(int a=0;a<k;a++) for(int b=0;b<k;b++) for(int c=b+1;c<k;c++){ if(a==b||a==c) continue; // C[k]+C[a] = C[b]+C[c]
      if((C[k]+C[a])%M==(C[b]+C[c])%M && a<b){ memset(v,0,n); v[k]=v[a]=1; v[b]=v[c]=-1; if(add(v)) return 1; for(int t=0;t<n;t++) v[t]=-v[t]; if(add(v)) return 1; } 
      if((C[k]+C[a])%M==(C[b]+C[c])%M && a>c){ memset(v,0,n); v[k]=v[a]=1; v[b]=v[c]=-1; if(add(v)) return 1; for(int t=0;t<n;t++) v[t]=-v[t]; if(add(v)) return 1; }
      if((C[k]+C[a])%M==(C[b]+C[c])%M && b<a && a<c){ memset(v,0,n); v[k]=v[a]=1; v[b]=v[c]=-1; if(add(v)) return 1; for(int t=0;t<n;t++) v[t]=-v[t]; if(add(v)) return 1; } }
  return 0; }
int head[MM], nxt[1<<N];
int cubeKill(void){ signed char v[N]; int m=n-1;
  for(int a=0;a<n;a++){ int idx[N],k=0; for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
    for(int r=0;r<M;r++) head[r]=-1;
    for(unsigned U=0;U<(1u<<m);U++){ int s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]+M; int val=s%M;
      for(int P=head[val];P>=0;P=nxt[P]){ unsigned S=P&~U,T=U&~P; int ss=__builtin_popcount(S),tt=__builtin_popcount(T);
        if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
        memset(v,0,n); for(int j=0;j<m;j++){ if(T>>j&1) v[idx[j]]=1; if(S>>j&1) v[idx[j]]=-1; } v[a]=ss-tt;
        if(nr<MAXR-2){ if(add(v)) return 1; if(ss-tt<=1){ for(int i=0;i<n;i++) v[i]=-v[i]; if(add(v)) return 1; } } }
      nxt[U]=head[val]; head[val]=U; } }
  return 0; }
void rec(int k,int last){ nodes++;
  if(k==n){ leaves++; int save=nr; if(!cubeKill()){ surv++; printf("survivor:"); for(int i=0;i<n;i++) printf(" %d",C[i]); printf("\n"); fflush(stdout);} nr=save; return; }
  for(int x=last+1;x<M;x++){ C[k]=x; inC[x]=k; int save=nr; if(!newrel(k)) rec(k+1,x); nr=save; inC[x]=-1;
    if(k==2 && x%10==0){ fprintf(stderr,"x3=%d leaves=%lld surv=%lld\n",x,leaves,surv); } } }
int main(){ for(int i=0;i<M;i++) inC[i]=-1; C[0]=0; C[1]=1; inC[0]=0; inC[1]=1; nr=0; rec(2,1);
  printf("n=8 M=127 sets containing {0,1}: leaves after AP/QUAD pruning %lld, survivors %lld, nodes %lld\n",leaves,surv,nodes); }
