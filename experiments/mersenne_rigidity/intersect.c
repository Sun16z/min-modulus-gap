// Unified test on all n-sets of Z/M (M = 2^(n-1)-1, 0 in C).  Short Delta-relations:
//   AP:   2e_y - e_x - e_z           (x + z = 2y)
//   QUAD: +-(e_x + e_y - e_z - e_w)  (x + y = z + w)
//   CUBE: anchored-cube collisions at every anchor, written 1_T + k e_a - 1_S (k >= 0; both signs if k = 0)
// Rule 1 (no colouring needed): two of them, r' != -r, with disjoint negative supports => r + r' is a
//   parity-even nonzero Delta-relation => C has no valid lift at all.
// Rule 2: otherwise solve <f, r> = 1 (mod 2) for all collected r and look for a balanced f.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,M,h,C[12],inC[1024]; long long tot,kill1,surv,bal,useAP,useQ,useCube;
#define MAXR 4096
signed char R[MAXR][12]; unsigned NM[MAXR]; int nr, kind[MAXR];
void add(signed char *v,int kd){ if(nr>=MAXR) return; memcpy(R[nr],v,n); unsigned m=0; for(int i=0;i<n;i++) if(v[i]<0) m|=1u<<i; NM[nr]=m; kind[nr]=kd; nr++; }
int isneg(int i,int j){ for(int t=0;t<n;t++) if(R[i][t]!=-R[j][t]) return 0; return 1; }
int head[1024], nxt[1<<12];
void leaf(void){ tot++; nr=0; signed char v[12];
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ int mid=(int)((long)(C[i]+C[j])*h%M); int y=inC[mid]; if(y>=0){ memset(v,0,n); v[y]=2; v[i]=v[j]=-1; add(v,0);} }
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) for(int c=a+1;c<n;c++) for(int d=c+1;d<n;d++){
    if(c==b||d==b) continue;
    if((C[a]+C[b]-C[c]-C[d])%M==0){ memset(v,0,n); v[a]=v[b]=1; v[c]=v[d]=-1; add(v,1); for(int i=0;i<n;i++) v[i]=-v[i]; add(v,1);} }
  int m=n-1;
  for(int a=0;a<n;a++){ int idx[12],k=0; for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
    for(int r=0;r<M;r++) head[r]=-1;
    for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]; int val=((s%M)+M)%M;
      for(int P=head[val];P>=0;P=nxt[P]){ unsigned S=P&~U,T=U&~P; int ss=__builtin_popcount(S),tt=__builtin_popcount(T);
        if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
        memset(v,0,n); for(int j=0;j<m;j++){ if(T>>j&1) v[idx[j]]=1; if(S>>j&1) v[idx[j]]=-1; } v[a]=ss-tt; add(v,2);
        if(ss==tt){ for(int i=0;i<n;i++) v[i]=-v[i]; add(v,2);} }
      nxt[U]=head[val]; head[val]=U; } }
  for(int i=0;i<nr;i++) for(int j=i+1;j<nr;j++) if(!(NM[i]&NM[j]) && !isneg(i,j)){ kill1++;
      int ki=kind[i]<kind[j]?kind[i]:kind[j], kj=kind[i]<kind[j]?kind[j]:kind[i];
      if(kj==0) useAP++; else if(kj==1) useQ++; else useCube++; return; }
  surv++;
  for(unsigned f=0; f<(1u<<n); f++){ int pc=__builtin_popcount(f); if(pc<2||n-pc<2) continue; int ok=1;
    for(int i=0;i<nr&&ok;i++){ int s=0; for(int j=0;j<n;j++) if(f>>j&1) s+=R[i][j]; if(!(s&1)) ok=0; }
    if(ok){ bal++; printf("balanced survivor: C="); for(int i=0;i<n;i++) printf(" %d",C[i]); printf(" f=%x\n",f); break; } } }
void rec(int k,int last){ if(k==n){ for(int i=0;i<M;i++) inC[i]=-1; for(int i=0;i<n;i++) inC[C[i]]=i; leaf(); for(int i=0;i<n;i++) inC[C[i]]=-1; return;} for(int x=last+1;x<M;x++){C[k]=x;rec(k+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); M=(1<<(n-1))-1; h=(M+1)/2; for(int i=0;i<M;i++) inC[i]=-1; C[0]=0; rec(1,0);
  printf("n=%d M=%d: sets %lld | rule 1 kills %lld (pair types: AP-only %lld, needs QUAD %lld, needs CUBE %lld) | survivors %lld | with balanced colouring %lld\n",n,M,tot,kill1,useAP,useQ,useCube,surv,bal); }
