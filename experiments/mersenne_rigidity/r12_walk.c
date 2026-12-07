/* rnd.c: random one-AP (DU) prefixes {−y,0,y} ⊔ W0, |W0| = n−4, built greedily with the exact
   Single-Ball extension test; for each, count legal last points E(W0) and the Cayley diameter.
   Usage: ./rnd n y samples seed */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int M,y,D[1<<15],q[1<<15];
static void bfs(int*W,int r){ int G[64],g=0; G[g++]=y; G[g++]=M-y; for(int i=0;i<r;i++)G[g++]=W[i];
  for(int i=0;i<M;i++)D[i]=999; D[0]=0; int h=0,t=0; q[t++]=0;
  while(h<t){int u=q[h++]; for(int j=0;j<g;j++){int v=u+G[j]; if(v>=M)v-=M; if(D[v]==999){D[v]=D[u]+1;q[t++]=v;}}}}
static int inC(int*W,int r,int z){ if(z==0||z==y||z==M-y)return 1; for(int i=0;i<r;i++)if(W[i]==z)return 1; return 0;}
static long long sumW(int*W,int r){long long s=0;for(int i=0;i<r;i++)s+=W[i];return s%M;}
/* legal by Lemma SB, given D for W (size r) */
static int legal(int*W,int r,int x){ if(inC(W,r,x))return 0; long long s=sumW(W,r);
  if(D[(s+x)%M] < r+3) return 0;
  for(int k=1;k<=r+1;k++){ long long z=((s-(long long)k*x)%M+M)%M; if(D[z] <= r+1-k) return 0; }
  return 1; }
static int half(int z){ return (z%2==0)? z/2 : (z+M)/2; }
static char mem[1<<15];
/* does adding x create a new 3-AP with C = {−y,0,y} ∪ W ? (mem marks C) */
static int newap(int*W,int r,int x){ int C[64],c=0; C[c++]=M-y; C[c++]=0; C[c++]=y; for(int i=0;i<r;i++)C[c++]=W[i];
  for(int i=0;i<c;i++){ int a=C[i]; if(mem[half((x+a)%M)]) return 1; int b=((2*x-a)%M+M)%M; if(b!=x && mem[b]) return 1; }
  return 0; }
static void setmem(int*W,int r,int v){ mem[0]=v; mem[y]=v; mem[M-y]=v; for(int i=0;i<r;i++) mem[W[i]]=v; }
/* walk.c: random walk on one-AP (DU) prefixes of size n-4, starting from the binary family
   {2^k - 2 : 3 <= k <= n-2}·y; each step removes a random point and adds a random admissible one.
   Usage: ./walk n y steps seed */
#include <stdint.h>
static uint64_t hsh(int*W,int R){ int a[64]; memcpy(a,W,sizeof(int)*R); for(int i=1;i<R;i++){int v=a[i],j=i-1; while(j>=0&&a[j]>v){a[j+1]=a[j];j--;} a[j+1]=v;}
  uint64_t h=1469598103934665603ULL; for(int i=0;i<R;i++){h^=(uint64_t)a[i]; h*=1099511628211ULL;} return h; }
int main(int argc,char**argv){ int n=atoi(argv[1]); y=atoi(argv[2]); long steps=atol(argv[3]); srand(atoi(argv[4]));
  M=(1<<(n-1))-1; int R=n-4; int W[64]; for(int k=3;k<=n-2;k++) W[k-3]=(int)(((long long)((1<<k)-2)*y)%M);
  { int V[64],r=0,ok=1; for(int i=0;i<R;i++){ bfs(V,r); setmem(V,r,1); if(!legal(V,r,W[i])||newap(V,r,W[i])) ok=0; setmem(V,r,0); V[r++]=W[i]; }
    if(!ok){ printf("n=%d y=%d: binary start is not a one-AP (DU) prefix\n",n,y); return 0; } }
  int *cand=malloc(sizeof(int)*M); long withE=0, Etot=0, dh[64]={0}, moves=0, stuck=0;
  static uint64_t tab[1<<22]; long nseen=0;
  for(long st=0; st<steps; st++){
    /* evaluate current prefix */
    bfs(W,R); int E=0; for(int x=0;x<M;x++) if(legal(W,R,x)) E++;
    int mx=0; for(int i=0;i<M;i++) if(D[i]>mx && D[i]<999) mx=D[i]; dh[mx<63?mx:63]++;
    uint64_t h=hsh(W,R)|1; { uint64_t p=h&((1<<22)-1); while(tab[p] && tab[p]!=h) p=(p+1)&((1<<22)-1); if(!tab[p]){ tab[p]=h; nseen++; } }
    if(E){ withE++; Etot+=E; printf("LEGAL E=%d W0=",E); for(int i=0;i<R;i++)printf(" %d",W[i]); printf("\n"); }
    /* move */
    int i=rand()%R; int V[64],r=0; for(int j=0;j<R;j++) if(j!=i) V[r++]=W[j];
    bfs(V,r); setmem(V,r,1); int nc=0; for(int x=0;x<M;x++) if(x!=W[i] && legal(V,r,x) && !newap(V,r,x)) cand[nc++]=x; setmem(V,r,0);
    if(nc){ V[r++]=cand[rand()%nc]; memcpy(W,V,sizeof(int)*R); moves++; } else stuck++;
  }
  printf("n=%d M=%d y=%d r=%d steps=%ld moves=%ld distinct prefixes=%ld prefixes-with-legal-x=%ld total-legal=%ld\ndiameter:",n,M,y,R,steps,moves,nseen,withE,Etot);
  for(int i=0;i<64;i++) if(dh[i]) printf(" %d:%ld",i,dh[i]); printf("\nlast W0:"); for(int i=0;i<R;i++)printf(" %d",W[i]); printf("\n"); return 0; }
