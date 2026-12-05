// Unified min-support statement (MS) on ALL n-sets.  Relations: AP, QUAD (both signs), CUBE at every anchor.
// Take r with minimum |N(r)| (ties: any).  Success if some anchor b in N(r) has a CUBE relation r' (at b) with
// N(r') ∩ N(r) = ∅ and r' != -r.  Variant B also allows r' to be any AP / QUAD relation.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,M,h,C[12],inC[1024]; long long tot, okA, okB, failB, failKilled; int printed;
#define MR 4096
signed char R[13][MR][12]; unsigned NM[13][MR]; int nr[13]; // slot n = global AP/QUAD
int head[1024], nxt[1<<12];
void push(int s, signed char *v){ if(nr[s]>=MR) return; memcpy(R[s][nr[s]],v,n); unsigned mm=0; for(int i=0;i<n;i++) if(v[i]<0) mm|=1u<<i; NM[s][nr[s]]=mm; nr[s]++; }
void collect(int a){ int m=n-1, idx[12],k=0; signed char v[12]; nr[a]=0; for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
  for(int r=0;r<M;r++) head[r]=-1;
  for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]; int val=((s%M)+M)%M;
    for(int P=head[val];P>=0;P=nxt[P]){ unsigned S=P&~U,T=U&~P; int ss=__builtin_popcount(S),tt=__builtin_popcount(T);
      if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
      memset(v,0,n); for(int j=0;j<m;j++){ if(T>>j&1) v[idx[j]]=1; if(S>>j&1) v[idx[j]]=-1; } v[a]=ss-tt; push(a,v);
      if(ss-tt<=1){ for(int i=0;i<n;i++) v[i]=-v[i]; push(a,v);} }
    nxt[U]=head[val]; head[val]=U; } }
int nearperf(int a){ int m=n-1; for(int i=0;i<nr[a];i++){ signed char *v=R[a][i]; int neg=0,pos=0; for(int t=0;t<n;t++){ if(t==a) continue; if(v[t]<0) neg++; if(v[t]>0) pos++; } if(!((pos==0&&neg>=m-1)||(neg==0&&pos>=m-1))) return 0; } return 1; }
long long npTot, npFail, failNoNP;
int isneg(signed char *x, signed char *y){ for(int t=0;t<n;t++) if(x[t]!=-y[t]) return 0; return 1; }
void leaf(void){ tot++; signed char v[12]; nr[n]=0;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ int y=inC[(int)((long)(C[i]+C[j])*h%M)]; if(y>=0){ memset(v,0,n); v[y]=2; v[i]=v[j]=-1; push(n,v);} }
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) for(int c=a+1;c<n;c++) for(int d=c+1;d<n;d++){ if(c==b||d==b) continue;
    if((C[a]+C[b]-C[c]-C[d])%M==0){ memset(v,0,n); v[a]=v[b]=1; v[c]=v[d]=-1; push(n,v); for(int i=0;i<n;i++) v[i]=-v[i]; push(n,v);} }
  for(int a=0;a<n;a++) collect(a);
  int mins=99; for(int s=0;s<=n;s++) for(int i=0;i<nr[s];i++){ int c=__builtin_popcount(NM[s][i]); if(c<mins) mins=c; }
  int sA=0,sB=0;
  for(int s=0;s<=n&&!sA;s++) for(int i=0;i<nr[s]&&!sA;i++){ unsigned N0=NM[s][i]; if(__builtin_popcount(N0)!=mins) continue;
    for(int b=0;b<n&&!sA;b++) if(N0>>b&1) for(int j=0;j<nr[b];j++) if(!(NM[b][j]&N0)&&!isneg(R[s][i],R[b][j])){sA=1;break;}
    if(!sB) for(int j=0;j<nr[n];j++) if(!(NM[n][j]&N0)&&!isneg(R[s][i],R[n][j])){sB=1;break;} }
  int np=0; for(int a=0;a<n;a++) if(nearperf(a)) np=1; if(np) npTot++;
  if(!(sA||sB)){ if(np) npFail++; else failNoNP++; }
  if(sA) okA++; if(sA||sB){ okB++; return; }
  failB++; if(0){ printed++; printf("MS fails: C="); for(int i=0;i<n;i++) printf(" %d",C[i]); printf(" (min |N| %d)\n",mins);} }
void rec(int k,int last){ if(k==n){ for(int i=0;i<n;i++) inC[C[i]]=i; leaf(); for(int i=0;i<n;i++) inC[C[i]]=-1; return;} for(int x=last+1;x<M;x++){C[k]=x;rec(k+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); M=(1<<(n-1))-1; h=(M+1)/2; for(int i=0;i<M;i++) inC[i]=-1; C[0]=0; rec(1,0);
  printf("sets with a near-perfect anchor %lld; MS failures with one %lld, without one %lld\n",npTot,npFail,failNoNP); printf("n=%d sets %lld: MS with CUBE at b in N(r) %lld; with AP/QUAD also allowed %lld; fails %lld\n",n,tot,okA,okB,failB); }
