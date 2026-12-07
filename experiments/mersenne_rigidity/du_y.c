// Usage: cc -O2 -o du_y du_y.c && ./du_y n y   (notes §6.47)
// Enumerate C = {-y,0,y} ⊔ W mod M = 2^(n-1)-1, |W| = n-3, W increasing,
// satisfying (DU) for the AP -y + y = 2*0 via Codex's exact criterion (§6.46):
//   subset sums of W injective, and for all U ⊆ W, x ∈ {±y} ∪ (W\U): D(s(U) - x) >= |U| + 1,
// where D(t) = least number of terms from {±y} ∪ W (with repetition) summing to t mod M.
// The criterion is monotone in W, so it prunes at every level. Prints survivors and whether
// each is an affine image of the binary set {0,1,2,4,...,2^(n-2)}.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, M, w, Y;
static int W[32];
static long long nodes, surv, nonbin;
static int isbin[1<<12];
static int binset[32];
static int check(int k){
  // subset sums
  static int ss[1<<12], rk[1<<12]; static int seen[1<<12];
  memset(seen,0,sizeof(int)*M);
  for(int U=0;U<(1<<k);U++){ int s=0,r=0; for(int i=0;i<k;i++) if(U>>i&1){s+=W[i];r++;} s%=M; if(seen[s]) return 0; seen[s]=1; ss[U]=s; rk[U]=r; }
  // BFS D
  static int D[1<<12], q[1<<12]; for(int t=0;t<M;t++) D[t]=1<<20;
  int h=0,tl=0; D[0]=0; q[tl++]=0;
  int g[34]; int ng=0; g[ng++]=Y; g[ng++]=M-Y; for(int i=0;i<k;i++) g[ng++]=W[i];
  while(h<tl){int t=q[h++]; for(int j=0;j<ng;j++){int u=(t+g[j])%M; if(D[u]>D[t]+1){D[u]=D[t]+1;q[tl++]=u;}}}
  for(int U=0;U<(1<<k);U++){
    int need=rk[U]+1;
    if(D[(ss[U]-Y+M)%M]<need) return 0;
    if(D[(ss[U]+Y)%M]<need) return 0;
    for(int i=0;i<k;i++) if(!(U>>i&1)) if(D[(ss[U]-W[i]+M)%M]<need) return 0;
  }
  return 1;
}
static int affine_binary(void){
  int C[32]; C[0]=M-Y;C[1]=0;C[2]=Y; for(int i=0;i<w;i++) C[3+i]=W[i];
  static char inC[1<<12]; memset(inC,0,M); for(int i=0;i<n;i++) inC[C[i]]=1;
  for(int u=1;u<M;u++){ // unit check
    int a=u,b=M; while(b){int t=a%b;a=b;b=t;} if(a!=1) continue;
    for(int c=0;c<M;c++){ int ok=1; for(int i=0;i<n&&ok;i++){ long v=((long)u*binset[i]+c)%M; if(!inC[v]) ok=0;} if(ok) return 1; }
  }
  return 0;
}
static void rec(int k,int lo){
  nodes++;
  if(k==w){ surv++; int ab=affine_binary(); if(!ab) nonbin++;
    if(1){ printf("%s W={",ab?"binary":"NONBIN"); for(int i=0;i<w;i++) printf("%d%s",W[i],i<w-1?",":"}\n"); }
    return; }
  for(int x=lo;x<=M-1;x++){ if(x==Y||x==M-Y) continue; W[k]=x; if(check(k+1)) rec(k+1,x+1); }
}
int main(int argc,char**argv){
  n=atoi(argv[1]); Y=atoi(argv[2]); M=(1<<(n-1))-1; w=n-3;
  for(int i=0;i<n;i++) binset[i]= i==0?0:(1<<(i-1));
  rec(0,1);
  printf("n=%d M=%d nodes=%lld survivors=%lld nonbinary=%lld\n",n,M,nodes,surv,nonbin);
}
