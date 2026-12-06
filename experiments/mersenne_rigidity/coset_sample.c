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
int main(int argc,char**argv){ n=argc>1?atoi(argv[1]):9; M=(1<<(n-1))-1; long R1=argc>2?atol(argv[2]):100000;
  // sets containing one or two FULL cosets of a small subgroup (order q | M, 3 <= q <= n-1), rest random
  for(int q=3;q<=n-1;q++) if(M%q==0){ int step=M/q; long t0=tested, s0=survnb;
    for(long r=0;r<R1;r++){ int k=0; int x=rnd()%M; for(int j=0;j<q;j++) C[k++]=md(x+(long)j*step);
      if(2*q<=n && (rnd()&1)){ int y=rnd()%M; for(int j=0;j<q;j++) C[k++]=md(y+(long)j*step); }
      while(k<n) C[k++]=rnd()%M; test("fullcoset"); }
    printf("q=%d: tested %ld, non-binary survivors %ld\n",q,tested-t0,survnb-s0); fflush(stdout); }
  // order-3 coset plus near-binary rest: u*{0,1,2,4,...} with 3 elements replaced by a coset
  if(M%3==0){ int step=M/3; long t0=tested,s0=survnb; int B[NX]; B[0]=0; for(int i=1;i<n;i++) B[i]=1<<(i-1);
    for(long r=0;r<R1;r++){ int u; do{ u=rnd()%M; }while(gcd(u,M)!=1); for(int t=0;t<n;t++) C[t]=md((long)u*B[t]); int p=rnd()%n; int x=C[p]; int a=(p+1+rnd()%(n-1))%n; int b; do{ b=rnd()%n; }while(b==p||b==a); C[a]=md(x+step); C[b]=md(x+2*step); test("bin+coset"); }
    printf("binary with an order-3 coset inserted: tested %ld, non-binary survivors %ld\n",tested-t0,survnb-s0); }
  printf("DONE n=%d M=%d tested %ld non-binary survivors %ld\n",n,M,tested,survnb); }
