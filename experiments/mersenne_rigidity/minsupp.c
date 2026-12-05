// Codex's test on AP-free, QUAD-free n-sets: take a CUBE relation r with minimum |negative support| (ties: any);
// is there an anchor b in N(r) whose cube has a relation r' with N(r') disjoint from N(r)?
// Report: sets tested, sets where the test succeeds, sets where it fails (and whether Rule 1 kills them otherwise).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,M,h,C[12],inC[1024]; long long tested, ok, fail, failKilled; int printed;
signed char R[12][4096][12]; unsigned NM[12][4096]; int nr[12];
int head[1024], nxt[1<<12];
void collect(int a){ int m=n-1, idx[12],k=0; signed char v[12]; nr[a]=0; for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
  for(int r=0;r<M;r++) head[r]=-1;
  for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]; int val=((s%M)+M)%M;
    for(int P=head[val];P>=0;P=nxt[P]){ unsigned S=P&~U,T=U&~P; int ss=__builtin_popcount(S),tt=__builtin_popcount(T);
      if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
      memset(v,0,n); for(int j=0;j<m;j++){ if(T>>j&1) v[idx[j]]=1; if(S>>j&1) v[idx[j]]=-1; } v[a]=ss-tt;
      for(int sg=0;sg<(ss-tt<=1?2:1);sg++){ if(sg) for(int i=0;i<n;i++) v[i]=-v[i];
        if(nr[a]<4096){ memcpy(R[a][nr[a]],v,n); unsigned mm=0; for(int i=0;i<n;i++) if(v[i]<0) mm|=1u<<i; NM[a][nr[a]]=mm; nr[a]++; } } }
    nxt[U]=head[val]; head[val]=U; } }
int isneg(signed char *x, signed char *y){ for(int t=0;t<n;t++) if(x[t]!=-y[t]) return 0; return 1; }
void leaf(void){
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(inC[(int)((long)(C[i]+C[j])*h%M)]>=0) return;
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) for(int c=a+1;c<n;c++) for(int d=c+1;d<n;d++){ if(c==b||d==b) continue; if((C[a]+C[b]-C[c]-C[d])%M==0) return; }
  tested++; for(int a=0;a<n;a++) collect(a);
  int mins=99; for(int a=0;a<n;a++) for(int i=0;i<nr[a];i++){ int s=__builtin_popcount(NM[a][i]); if(s<mins) mins=s; }
  int success=0;
  for(int a=0;a<n&&!success;a++) for(int i=0;i<nr[a]&&!success;i++){ unsigned S=NM[a][i]; if(__builtin_popcount(S)!=mins) continue;
    for(int b=0;b<n&&!success;b++) if(S>>b&1) for(int j=0;j<nr[b];j++) if(!(NM[b][j]&S) && !isneg(R[a][i],R[b][j])){ success=1; break; } }
  if(success){ ok++; return; }
  fail++; int killed=0;
  for(int a=0;a<n&&!killed;a++) for(int i=0;i<nr[a]&&!killed;i++) for(int b=a;b<n&&!killed;b++) for(int j=(b==a?i+1:0);j<nr[b];j++) if(!(NM[a][i]&NM[b][j])&&!isneg(R[a][i],R[b][j])){killed=1;break;}
  if(killed) failKilled++;
  if(printed<5){ printed++; printf("fail: C="); for(int i=0;i<n;i++) printf(" %d",C[i]); printf("  (min |N| = %d, killed otherwise: %d)\n",mins,killed); } }
void rec(int k,int last){ if(k==n){ for(int i=0;i<n;i++) inC[C[i]]=i; leaf(); for(int i=0;i<n;i++) inC[C[i]]=-1; return;} for(int x=last+1;x<M;x++){C[k]=x;rec(k+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); M=(1<<(n-1))-1; h=(M+1)/2; for(int i=0;i<M;i++) inC[i]=-1; C[0]=0; rec(1,0);
  printf("n=%d AP-free & QUAD-free sets %lld: min-support test succeeds %lld, fails %lld (of which killed by some other pair %lld)\n",n,tested,ok,fail,failKilled); }
