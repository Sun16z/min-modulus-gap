// Star-AC test: n-sets C ∋ 0 mod M = 2^(n-1)-1 whose AP graph (edges = endpoint pairs {x,z} of x+z=2y) is nonempty and
// all edges contain 0. Killed if some anchored-cube relation r (any anchor, both Δ directions) has N(r) disjoint from some edge.
// n=8 (M=127 prime): normalise a leaf to 1, so C ⊇ {0,1,64}.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,M,h,C[12],inC[256],K; long tested,surv,nonbin;
int head[256], nxt[1<<11];
int md(long x){ x%=M; return x<0?x+M:x; }
// returns 1 if an AP edge not containing element index 0 exists among first k elements, sets edge masks
int edges(int k, unsigned *E, int *ne){ *ne=0; for(int i=0;i<k;i++) for(int j=i+1;j<k;j++){ int y=inC[md((long)(C[i]+C[j])*h)]; if(y>=0 && y<k && y!=i && y!=j){ if(i!=0 && j!=0) return 1; E[(*ne)++]=(1u<<i)|(1u<<j); } } return 0; }
int KA,KS,KT; int cubekill_from(unsigned *E,int ne,int a0,int a1){ int m=n-1;
  for(int a=a0;a<a1;a++){ int idx[12],k=0; for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
    for(int r=0;r<M;r++) head[r]=-1;
    for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]; int val=md(s);
      for(int P=head[val];P>=0;P=nxt[P]){ unsigned S=P&~U,T=U&~P; int ss=__builtin_popcount(S),tt=__builtin_popcount(T);
        if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
        unsigned NS=0,NT=0; for(int j=0;j<m;j++){ if(S>>j&1) NS|=1u<<idx[j]; if(T>>j&1) NT|=1u<<idx[j]; }
        for(int e=0;e<ne;e++){ if(!(NS&E[e])){KA=a;KS=NS;KT=NT; return 1;} if(ss-tt<=1){ unsigned NN=NT|(ss-tt==1?(1u<<a):0); if(!(NN&E[e])){KA=a;KS=NN;KT=NS; return 1;} } } }
      nxt[U]=head[val]; head[val]=U; } }
  return 0; }
int cubekill(unsigned*E,int ne){ return cubekill_from(E,ne,0,n); }
int B[12]; long cent, roleh[4][16], lh[16], lwh[16][16]; 
int isbin(void){ for(int u=1;u<M;u++){ int g=u,hh=M; while(hh){int t=g%hh; g=hh; hh=t;} if(g!=1) continue;
    for(int c0=0;c0<n;c0++){ int ok=1; for(int i=1;i<n&&ok;i++) if(inC[md(C[c0]+(long)u*B[i])]<0) ok=0; if(ok) return 1; } } return 0; }
void rec(int k,int last){ unsigned E[64]; int ne;
  if(edges(k,E,&ne)) return;
  if(k==n){ if(ne==0) return; tested++;
    if(!cubekill_from(E,ne,0,1)){ cent++; unsigned Vm=0; for(int e=0;e<ne;e++) Vm|=E[e]&~1u; int l=__builtin_popcount(Vm); lh[l]++;
      // midpoints set
      unsigned Ym=0; for(int i=1;i<n;i++) if(Vm>>i&1){ int y=inC[md((long)C[i]*h)]; Ym|=1u<<y; }
      int nvy=__builtin_popcount(Ym&Vm); lwh[l][nvy]++;
      if(cubekill_from(E,ne,1,n)){ int role= (Vm>>KA&1)?1 : (Ym>>KA&1)?2 : 3; roleh[role][l]++; } }
    if(!cubekill(E,ne)){ surv++; if(!isbin()){ nonbin++; printf("NONBINARY star survivor:"); for(int i=0;i<n;i++) printf(" %d",C[i]); printf("\n"); fflush(stdout);} } return; }
  for(int x=last+1;x<M;x++){ if(inC[x]>=0) continue; C[k]=x; inC[x]=k; rec(k+1,x); inC[x]=-1; } }
int main(int argc,char**argv){ n=atoi(argv[1]); M=(1<<(n-1))-1; h=(M+1)/2; B[0]=0; for(int i=1;i<n;i++) B[i]=1<<(i-1);
  for(int i=0;i<M;i++) inC[i]=-1; C[0]=0; inC[0]=0;
  if(n>=8){ C[1]=1; inC[1]=1; C[2]=h; inC[h]=2; rec(3,1); } else rec(1,0);
  printf("passed centre %ld\n",cent); for(int l=0;l<16;l++) if(lh[l]){ printf(" leaves=%d: %ld  (#leaves whose half is a leaf:",l,lh[l]); for(int j=0;j<16;j++) if(lwh[l][j]) printf(" %d:%ld",j,lwh[l][j]); printf(")  killer anchor leaf/midpoint(nonleaf)/other: %ld %ld %ld\n",roleh[1][l],roleh[2][l],roleh[3][l]); }
  printf("n=%d M=%d star-at-0 sets tested %ld, survive AP x CUBE %ld, non-binary %ld\n",n,M,tested,surv,nonbin); }
