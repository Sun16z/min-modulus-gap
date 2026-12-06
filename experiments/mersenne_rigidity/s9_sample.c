// Conjecture S stress test at n = 9, M = 255 = 3*5*17 (also any n,M via argv).
// survives(C): collect all AP / QUAD / CUBE relations in L∩Δ, return 1 if no two (non-antipodal) have disjoint negative supports.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define NX 12
#define MAXR 400000
int n,M,C[NX],inC[4096];
signed char R[MAXR][NX]; unsigned NM[MAXR]; int nr;
static unsigned long long rs=88172645463325252ULL;
static unsigned long long rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static int clash(int i){ for(int j=0;j<i;j++) if(!(NM[i]&NM[j])){ int anti=1; for(int t=0;t<n;t++) if(R[i][t]!=-R[j][t]){anti=0;break;} if(!anti) return 1; } return 0; }
static int add(signed char *v){ if(nr>=MAXR) return 0; memcpy(R[nr],v,n); unsigned m=0; for(int i=0;i<n;i++) if(v[i]<0) m|=1u<<i; NM[nr]=m; nr++; return clash(nr-1); }
static int md(long x){ x%=M; return x<0?x+M:x; }
int head[4096], nxt[1<<NX];
int killed(void){ signed char v[NX]; nr=0;
  for(int i=0;i<4096;i++) inC[i]=-1; for(int i=0;i<n;i++) inC[C[i]]=i;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) for(int y=0;y<n;y++) if(y!=i&&y!=j&&md(C[i]+C[j])==md(2*C[y])){ memset(v,0,n); v[y]=2; v[i]=v[j]=-1; if(add(v)) return 1; }
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) for(int c=0;c<n;c++) for(int d=c+1;d<n;d++){ if(c<=a) continue; if(c==b||d==a||d==b) continue;
      if(md(C[a]+C[b])==md(C[c]+C[d])){ memset(v,0,n); v[a]=v[b]=1; v[c]=v[d]=-1; if(add(v)) return 1; for(int t=0;t<n;t++) v[t]=-v[t]; if(add(v)) return 1; } }
  int m=n-1;
  for(int a=0;a<n;a++){ int idx[NX],k=0; for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
    for(int r=0;r<M;r++) head[r]=-1;
    for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]+M; int val=s%M;
      for(int P=head[val];P>=0;P=nxt[P]){ unsigned S=P&~U,T=U&~P; int ss=__builtin_popcount(S),tt=__builtin_popcount(T);
        if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
        memset(v,0,n); for(int j=0;j<m;j++){ if(T>>j&1) v[idx[j]]=1; if(S>>j&1) v[idx[j]]=-1; } v[a]=ss-tt;
        if(add(v)) return 1; if(ss-tt<=1){ for(int i=0;i<n;i++) v[i]=-v[i]; if(add(v)) return 1; } }
      nxt[U]=head[val]; head[val]=U; } }
  return 0; }
int gcd(int a,int b){ while(b){int t=a%b;a=b;b=t;} return a; }
int isbinary(void){ // affine image of {0,1,2,4,...,2^(n-2)}?
  int B[NX]; B[0]=0; for(int i=1;i<n;i++) B[i]=1<<(i-1);
  for(int u=1;u<M;u++){ if(gcd(u,M)!=1) continue; for(int c0=0;c0<n;c0++){ int c=md(C[c0]); int ok=1; // B[0]->C[c0]
      for(int i=1;i<n&&ok;i++){ int y=md(c+(long)u*B[i]); if(inC[y]<0) ok=0; } if(ok) return 1; } } return 0; }
int distinct(void){ for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(C[i]==C[j]) return 0; return 1; }
long tested, surv, survnb;
void test(const char *tag){ if(!distinct()) return; tested++; if(!killed()){ surv++; if(!isbinary()){ survnb++; printf("NONBINARY survivor [%s]:",tag); for(int i=0;i<n;i++) printf(" %d",C[i]); printf("\n"); fflush(stdout);} } }
int main(int argc,char**argv){ n=argc>1?atoi(argv[1]):9; M=(1<<(n-1))-1; long R1=argc>2?atol(argv[2]):200000; int B[NX]; B[0]=0; for(int i=1;i<n;i++) B[i]=1<<(i-1);
  // (1) binary set with one or two elements replaced (all choices)
  for(int i=0;i<n;i++) for(int x=0;x<M;x++){ for(int t=0;t<n;t++) C[t]=B[t]; C[i]=x; test("bin-1"); }
  printf("after bin-1: tested %ld surv %ld nonbinary %ld\n",tested,surv,survnb); fflush(stdout);
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) for(int x=0;x<M;x++) for(int y=0;y<M;y++){ for(int t=0;t<n;t++) C[t]=B[t]; C[i]=x; C[j]=y; test("bin-2"); }
  printf("after bin-2: tested %ld surv %ld nonbinary %ld\n",tested,surv,survnb); fflush(stdout);
  // (2) uniform random sets
  for(long r=0;r<R1;r++){ for(int t=0;t<n;t++) C[t]=rnd()%M; test("random"); }
  printf("after random: tested %ld surv %ld nonbinary %ld\n",tested,surv,survnb); fflush(stdout);
  // (3) random AP-free QUAD-free (Sidon-type) sets, the CUBE-only case (d)
  long got=0; for(long r=0;got<R1/4 && r<200*R1;r++){ int k=0; int tries=0; while(k<n && tries<5000){ tries++; int x=rnd()%M; int ok=1; C[k]=x;
        for(int i=0;i<=k&&ok;i++) for(int j=i;j<=k&&ok;j++) for(int a=0;a<=k&&ok;a++) for(int b=a;b<=k&&ok;b++){ if(i==a&&j==b) continue; if((i==j&&i==k)||(a==b&&a==k)) {} if(md(C[i]+C[j])==md(C[a]+C[b])) ok=0; }
        if(ok) k++; } if(k<n) continue; got++; test("sidon"); }
  printf("after sidon (%ld sets): tested %ld surv %ld nonbinary %ld\n",got,tested,surv,survnb); fflush(stdout);
  // (4) sets concentrated on cosets of subgroups (divisor structure of M)
  for(int d=2; d<M; d++) if(M%d==0 && M/d>=n) for(long r=0;r<R1/20;r++){ int base=rnd()%M; int extra=rnd()%3; for(int t=0;t<n;t++){ if(t<n-extra) C[t]=md(base+(long)d*(rnd()%(M/d))); else C[t]=rnd()%M; } test("coset"); }
  printf("after coset: tested %ld surv %ld nonbinary %ld\n",tested,surv,survnb);
  // (5) signed-binary / Fonollosa-type perturbations: u*{±2^i} with random signs, and {2^k-1}
  for(long r=0;r<R1;r++){ int u=rnd()%M; if(gcd(u,M)!=1) continue; C[0]=0; for(int i=1;i<n;i++){ int s=(rnd()&1)?1:-1; C[i]=md((long)s*u*B[i]); } if(rnd()%2){ int i=1+rnd()%(n-1); C[i]=md(C[i]+ (long)u*((rnd()%5)-2)); } test("signed"); }
  printf("after signed: tested %ld surv %ld nonbinary %ld\n",tested,surv,survnb);
  printf("DONE n=%d M=%d tested %ld survivors %ld nonbinary survivors %ld\n",n,M,tested,surv,survnb); }
