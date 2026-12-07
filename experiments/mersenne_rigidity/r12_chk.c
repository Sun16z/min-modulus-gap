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
int main(int argc,char**argv){ M=atoi(argv[1]); y=atoi(argv[2]); static char L[8192];
  while(fgets(L,sizeof L,stdin)){ if(strncmp(L,"PRE",3))continue; int V[64],R=0; char*p=L+3,*e;
    for(;;){long v=strtol(p,&e,10); if(e==p)break; V[R++]=(int)v; p=e;}
    int W[64],r=0,du=1,ap=1;
    for(int i=0;i<R;i++){ bfs(W,r); setmem(W,r,1); if(!legal(W,r,V[i])) du=0; if(newap(W,r,V[i])) ap=0; setmem(W,r,0); W[r++]=V[i]; }
    printf("DU=%d oneAP=%d :%s",du,ap,L+3); }
  return 0; }
