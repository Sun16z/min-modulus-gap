// Verify agy's Lemma E2: every excess-2 normal form (sign flips of type N) has an S-witness.
// C = {0, e0*1, e1*2, ..., e_{m-2}*2^{m-2}, e_{m-1}*(2^{m-1}-2)} mod 2^m-1, all sign vectors.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 16
#define MAXR 400000
typedef struct { signed char c[MAXN]; unsigned neg; } rel;
static rel R[MAXR]; static int nr;
static int n, M, C[MAXN];
static long head[1<<14], nxt[1<<15];
static void add(int *v){ // v integer coeffs, check Delta, store
  unsigned neg=0; int nz=0;
  for(int i=0;i<n;i++){ if(v[i]<-1) return; if(v[i]==-1) neg|=1u<<i; if(v[i]) nz=1; }
  if(!nz) return;
  if(nr<MAXR){ for(int i=0;i<n;i++) R[nr].c[i]=v[i]; R[nr].neg=neg; nr++; }
}
static int excess(int a){ // excess at anchor a
  static char seen[1<<14]; memset(seen,0,M); int img=0;
  int k=n-1; int idx[MAXN],t=0; for(int i=0;i<n;i++) if(i!=a) idx[t++]=i;
  for(long s=0;s<(1L<<k);s++){ long sum=0; for(int j=0;j<k;j++) if(s>>j&1) sum+=C[idx[j]]-C[a]; sum%=M; if(sum<0) sum+=M; if(!seen[sum]){seen[sum]=1;img++;} }
  return (int)((1L<<k)-img);
}
static void cubes(int a){
  int k=n-1; int idx[MAXN],t=0; for(int i=0;i<n;i++) if(i!=a) idx[t++]=i;
  for(int i=0;i<M;i++) head[i]=-1;
  for(long s=0;s<(1L<<k);s++){ long sum=0; for(int j=0;j<k;j++) if(s>>j&1) sum+=C[idx[j]]-C[a]; sum%=M; if(sum<0) sum+=M;
    for(long u=head[sum];u!=-1;u=nxt[u]){ // pair (u,s)
      int v[MAXN]={0}; int su=0, ss=0;
      for(int j=0;j<k;j++){ int bu=u>>j&1, bs=s>>j&1; if(bu&&!bs){v[idx[j]]+=1;su++;} if(bs&&!bu){v[idx[j]]-=1;ss++;} }
      v[a]+= ss-su; // sum zero
      add(v); int w[MAXN]; for(int i=0;i<n;i++) w[i]=-v[i]; add(w);
    }
    nxt[s]=head[sum]; head[sum]=s; }
}
static int witness(void){
  for(int i=0;i<nr;i++) for(int j=i+1;j<nr;j++) if(!(R[i].neg&R[j].neg)){
    int anti=1, same=1; for(int t=0;t<n;t++){ if(R[i].c[t]!=-R[j].c[t]) anti=0; if(R[i].c[t]!=R[j].c[t]) same=0; }
    if(!anti && !same) return 1; }
  return 0;
}
int main(int argc,char**argv){
  int m0=atoi(argv[1]), m1=atoi(argv[2]);
  for(int m=m0;m<=m1;m++){ n=m+1; M=(1<<m)-1; long tot=0,distinct=0,exc2=0,nowit=0;
    for(int sg=0;sg<(1<<m);sg++){ tot++;
      long base[MAXN]; for(int i=0;i<=m-2;i++) base[i]=1L<<i; base[m-1]=(1L<<(m-1))-2;
      C[0]=0; int ok=1;
      for(int i=0;i<m;i++){ long x=(sg>>i&1)? (M-base[i])%M : base[i]%M; C[i+1]=(int)x; }
      for(int i=0;i<n&&ok;i++) for(int j=i+1;j<n;j++) if(C[i]==C[j]) {ok=0;break;}
      if(!ok) continue; distinct++;
      int e=excess(0); if(e!=2) continue; exc2++;
      nr=0; for(int a=0;a<n;a++) cubes(a);
      if(!witness()){ nowit++; printf("m=%d NO WITNESS sg=%x:",m,sg); for(int i=0;i<n;i++) printf(" %d",C[i]); printf("\n"); }
    }
    printf("m=%d n=%d M=%d signvecs=%ld distinct=%ld excess2_at_0=%ld no_witness=%ld\n",m,n,M,tot,distinct,exc2,nowit); fflush(stdout);
  }
}
