/* rnd.c: random one-AP (DU) prefixes {−y,0,y} ⊔ W0, |W0| = n−4, built greedily with the exact
   Single-Ball extension test; for each, count legal last points E(W0) and the Cayley diameter.
   Usage: ./rnd n y samples seed */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define UNSEEN 1000000  /* not-yet-visited marker; must exceed every real distance (round-12 red team: 999 could be a real distance once M > 1000) */
static int M,y,D[1<<15],q[1<<15];
static void bfs(int*W,int r){ int G[64],g=0; G[g++]=y; G[g++]=M-y; for(int i=0;i<r;i++)G[g++]=W[i];
  for(int i=0;i<M;i++)D[i]=UNSEEN; D[0]=0; int h=0,t=0; q[t++]=0;
  while(h<t){int u=q[h++]; for(int j=0;j<g;j++){int v=u+G[j]; if(v>=M)v-=M; if(D[v]==UNSEEN){D[v]=D[u]+1;q[t++]=v;}}}}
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
static int R, found; static long nodes, budget; static int Wst[64];
static long Ecount=0, withE=0, dh[64];
static void shuffle(int*a,int n){ for(int i=n-1;i>0;i--){int j=rand()%(i+1);int t=a[i];a[i]=a[j];a[j]=t;} }
static int dfs(int r){ /* returns 1 when a full prefix was found (stop this restart) */
  if(++nodes>budget) return 1;
  if(r==R){ bfs(Wst,R); int E=0; for(int x=0;x<M;x++) if(legal(Wst,R,x)) E++;
    int mx=0; for(int i=0;i<M;i++) if(D[i]>mx) mx=D[i]; dh[mx<63?mx:63]++;
    if(E){ withE++; Ecount+=E; printf("LEGAL E=%d W0=",E); for(int i=0;i<R;i++)printf(" %d",Wst[i]); printf("\n"); }
    if(found<5){ printf("SAMPLE W0="); for(int i=0;i<R;i++)printf(" %d",Wst[i]); printf("\n"); }
    found++; return 1; }
  bfs(Wst,r); setmem(Wst,r,1); int *cand=malloc(sizeof(int)*M), nc=0;
  for(int x=0;x<M;x++) if(legal(Wst,r,x) && !newap(Wst,r,x)) cand[nc++]=x;
  setmem(Wst,r,0); shuffle(cand,nc); if(nc>6) nc=6;   /* random branching, width 6 */
  for(int i=0;i<nc;i++){ Wst[r]=cand[i]; if(dfs(r+1)){ free(cand); return 1; } }
  free(cand); return 0; }
int main(int argc,char**argv){ int n=atoi(argv[1]); y=atoi(argv[2]); int S=atoi(argv[3]); srand(atoi(argv[4])); budget=atol(argv[5]);
  M=(1<<(n-1))-1; R=n-4; long restarts=0, totnodes=0;
  while(found<S && restarts<20*S){ restarts++; nodes=0; dfs(0); totnodes+=nodes; }
  printf("n=%d M=%d y=%d r=%d full prefixes found=%d (restarts %ld, nodes %ld) prefixes-with-legal-x=%ld total-legal=%ld\ndiameter:",n,M,y,R,found,restarts,totnodes,withE,Ecount);
  for(int i=0;i<64;i++) if(dh[i]) printf(" %d:%ld",i,dh[i]); printf("\n"); return 0; }
