// For every set killed by Rule 1, find the killing pair (r, r') minimising max(|supp r|, |supp r'|) and record
// (that max, the two relation "types").  Types: B = entries in {-1,0,1}; H = one entry k >= 2.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,M,h,C[12],inC[1024]; long long hist[16], typ[3][16], tot, surv;
#define MAXR 8192
signed char R[MAXR][12]; unsigned NM[MAXR]; int SUP[MAXR], HV[MAXR], nr;
void add(signed char *v){ if(nr>=MAXR) return; for(int i=0;i<nr;i++) if(!memcmp(R[i],v,n)) return; memcpy(R[nr],v,n); unsigned m=0; int s=0,hv=0; for(int i=0;i<n;i++){ if(v[i]<0) m|=1u<<i; if(v[i]) s++; if(v[i]>=2) hv=1; } NM[nr]=m; SUP[nr]=s; HV[nr]=hv; nr++; }
int isneg(int i,int j){ for(int t=0;t<n;t++) if(R[i][t]!=-R[j][t]) return 0; return 1; }
int head[1024], nxt[1<<12];
void leaf(void){ tot++; nr=0; signed char v[12]; int m=n-1;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ int y=inC[(int)((long)(C[i]+C[j])*h%M)]; if(y>=0){ memset(v,0,n); v[y]=2; v[i]=v[j]=-1; add(v);} }
  for(int a=0;a<n;a++){ int idx[12],k=0; for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
    for(int r=0;r<M;r++) head[r]=-1;
    for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]; int val=((s%M)+M)%M;
      for(int P=head[val];P>=0;P=nxt[P]){ unsigned S=P&~U,T=U&~P; int ss=__builtin_popcount(S),tt=__builtin_popcount(T);
        if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
        memset(v,0,n); for(int j=0;j<m;j++){ if(T>>j&1) v[idx[j]]=1; if(S>>j&1) v[idx[j]]=-1; } v[a]=ss-tt; add(v);
        if(ss-tt<=1){ for(int i=0;i<n;i++) v[i]=-v[i]; add(v);} }
      nxt[U]=head[val]; head[val]=U; } }
  int best=99,bt=-1;
  for(int i=0;i<nr;i++) for(int j=i+1;j<nr;j++) if(!(NM[i]&NM[j])&&!isneg(i,j)){ int mx=SUP[i]>SUP[j]?SUP[i]:SUP[j]; int t=HV[i]+HV[j];
      if(mx<best||(mx==best&&t<bt)){best=mx;bt=t;} }
  if(best==99){surv++;return;} hist[best]++; typ[bt][best]++; }
void rec(int k,int last){ if(k==n){ for(int i=0;i<n;i++) inC[C[i]]=i; leaf(); for(int i=0;i<n;i++) inC[C[i]]=-1; return;} for(int x=last+1;x<M;x++){C[k]=x;rec(k+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); M=(1<<(n-1))-1; h=(M+1)/2; for(int i=0;i<M;i++) inC[i]=-1; C[0]=0; rec(1,0);
  printf("n=%d sets %lld survivors %lld\n  min over killing pairs of max support: count [BB, BH, HH]\n",n,tot,surv);
  for(int s=0;s<16;s++) if(hist[s]) printf("  %2d: %lld  [%lld, %lld, %lld]\n",s,hist[s],typ[0][s],typ[1][s],typ[2][s]); }
