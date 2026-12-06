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
int KA,KS,KT,KK; int cubekill_from(unsigned *E,int ne,int a0,int a1){ int m=n-1;
  for(int a=a0;a<a1;a++){ int idx[12],k=0; for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
    for(int r=0;r<M;r++) head[r]=-1;
    for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]; int val=md(s);
      for(int P=head[val];P>=0;P=nxt[P]){ unsigned S=P&~U,T=U&~P; int ss=__builtin_popcount(S),tt=__builtin_popcount(T);
        if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
        unsigned NS=0,NT=0; for(int j=0;j<m;j++){ if(S>>j&1) NS|=1u<<idx[j]; if(T>>j&1) NT|=1u<<idx[j]; }
        for(int e=0;e<ne;e++){ if(!(NS&E[e])){KA=a;KS=NS;KT=NT;KK=ss-tt; return 1;} if(ss-tt<=1){ unsigned NN=NT|(ss-tt==1?(1u<<a):0); if(!(NN&E[e])){KA=a;KS=NN;KT=NS;KK=-1; return 1;} } } }
      nxt[U]=head[val]; head[val]=U; } }
  return 0; }
int cubekill(unsigned*E,int ne){ return cubekill_from(E,ne,0,n); }
int B[12]; long hard, parh[4]; int pr; long oneap, byrole[8], combo[16]; long shapeh[12][12][12];
int anchorkills(unsigned*E,int ne,int a){ KA=-1; return cubekill_from(E,ne,a,a+1); }
int isbin(void){ for(int u=1;u<M;u++){ int g=u,hh=M; while(hh){int t=g%hh; g=hh; hh=t;} if(g!=1) continue;
    for(int c0=0;c0<n;c0++){ int ok=1; for(int i=1;i<n&&ok;i++) if(inC[md(C[c0]+(long)u*B[i])]<0) ok=0; if(ok) return 1; } } return 0; }
void rec(int k,int last){ unsigned E[64]; int ne;
  if(edges(k,E,&ne)) return;
  if(k==n){ if(ne==0) return; tested++;
    if(ne==1 && !anchorkills(E,ne,0)){ oneap++; int vi=-1; for(int i=1;i<n;i++) if(E[0]>>i&1) vi=i; int yi=inC[md((long)C[vi]*h)];
      int ky=anchorkills(E,ne,yi), kv=anchorkills(E,ne,vi); int kw=0; for(int a=1;a<n;a++) if(a!=vi&&a!=yi&&anchorkills(E,ne,a)){kw=1;break;}
      combo[ky|(kv<<1)|(kw<<2)]++;
      if(!ky && !kv){ hard++; int np=0; for(int i=1;i<n;i++) if(i!=vi&&i!=yi){ int j=inC[md(C[i]+C[vi])]; if(j>0 && j!=vi && j!=yi) np++; } parh[np<4?np:3]++;
        if(np==0 && pr<5){ pr++; printf("AP-Q1 COUNTEREXAMPLE:"); for(int i=0;i<n;i++) printf(" %d",C[i]); printf("\n"); } }
      if(ky){ anchorkills(E,ne,yi); int s1=__builtin_popcount(KS), t1=__builtin_popcount(KT); shapeh[s1][t1][(KS>>0&1)+2*(KS>>vi&1)]++; } }
    if(!cubekill(E,ne)){ surv++; if(!isbin()){ nonbin++; printf("NONBINARY star survivor:"); for(int i=0;i<n;i++) printf(" %d",C[i]); printf("\n"); fflush(stdout);} } return; }
  for(int x=last+1;x<M;x++){ if(inC[x]>=0) continue; C[k]=x; inC[x]=k; rec(k+1,x); inC[x]=-1; } }
int main(int argc,char**argv){ n=atoi(argv[1]); M=(1<<(n-1))-1; h=(M+1)/2; B[0]=0; for(int i=1;i<n;i++) B[i]=1<<(i-1);
  for(int i=0;i<M;i++) inC[i]=-1; C[0]=0; inC[0]=0;
  if(n>=8){ C[1]=1; inC[1]=1; C[2]=h; inC[h]=2; rec(3,1); } else rec(1,0);
  printf("hard (v,y fail) %ld, parallel pairs 0/1/2/3+: %ld %ld %ld %ld\n",hard,parh[0],parh[1],parh[2],parh[3]); printf("one-AP sets passing centre: %ld\n combos (y,v,w-anchors kill):",oneap); for(int c=0;c<8;c++) printf(" [y%d v%d w%d]=%ld",c&1,c>>1&1,c>>2&1,combo[c]); printf("\n killer shapes at y (|S|,|T|, S contains 0/v code):"); for(int a=0;a<12;a++) for(int b=0;b<12;b++) for(int c=0;c<4;c++) if(shapeh[a][b][c]) printf(" (%d,%d,%d):%ld",a,b,c,shapeh[a][b][c]); printf("\n");
  printf("n=%d M=%d star-at-0 sets tested %ld, survive AP x CUBE %ld, non-binary %ld\n",n,M,tested,surv,nonbin); }
