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
/* walk.c: random walk on one-AP (DU) prefixes of size n-4, starting from the binary family
   {2^k - 2 : 3 <= k <= n-2}·y; each step removes a random point and adds a random admissible one.
   Usage: ./walk n y steps seed */
#include <stdint.h>
static uint64_t hsh(int*W,int R){ int a[64]; memcpy(a,W,sizeof(int)*R); for(int i=1;i<R;i++){int v=a[i],j=i-1; while(j>=0&&a[j]>v){a[j+1]=a[j];j--;} a[j+1]=v;}
  uint64_t h=1469598103934665603ULL; for(int i=0;i<R;i++){h^=(uint64_t)a[i]; h*=1099511628211ULL;} return h; }
int main(int argc,char**argv){ int n=atoi(argv[1]); y=atoi(argv[2]); long steps=atol(argv[3]); srand(atoi(argv[4]));
  if(y!=1){ printf("r12_walk assumes y = 1 (the K_d and p2 statistics hard-code it)\n"); return 1; }
  M=(1<<(n-1))-1; int R=n-4; int W[64]; for(int k=3;k<=n-2;k++) W[k-3]=(int)(((long long)((1<<k)-2)*y)%M);
  { int V[64],r=0,ok=1; for(int i=0;i<R;i++){ bfs(V,r); setmem(V,r,1); if(!legal(V,r,W[i])||newap(V,r,W[i])) ok=0; setmem(V,r,0); V[r++]=W[i]; }
    if(!ok){ printf("n=%d y=%d: binary start is not a one-AP (DU) prefix\n",n,y); return 0; } }
  static int D0[1<<15],D1[1<<15],D2[1<<15],D3[1<<15]; long kfail[2][4]={{0}}, kcnt[2]={0}, holed[2]={0}, rhpts=0, rhmid=0;
  int *cand=malloc(sizeof(int)*M); long withE=0, Etot=0, dh[64]={0}, moves=0, stuck=0;
  static uint64_t tab[1<<22]; long nseen=0;
  for(long st=0; st<steps; st++){
    /* evaluate current prefix */
    bfs(W,R); int E=0; for(int x=0;x<M;x++) if(legal(W,R,x)) E++;
    int mx=0; for(int i=0;i<M;i++) if(D[i]>mx && D[i]<UNSEEN) mx=D[i]; dh[mx<63?mx:63]++;
    uint64_t h=hsh(W,R)|1; { uint64_t p=h&((1<<22)-1); while(tab[p] && tab[p]!=h) p=(p+1)&((1<<22)-1); if(!tab[p]){ tab[p]=h; nseen++; } }
    { /* K_d (subset + at most d duplicated pairs + ±y) at radius r+2, versus H_{r+2}; y must be 1 here */
      int Lr=R+2, nb=1<<R, nH=0, nK[4]={0}; long sg=sumW(W,R);
      for(int z=0;z<M;z++) D0[z]=UNSEEN;
      for(int U=0;U<nb;U++){ long ss=0; int hh=0; for(int i=0;i<R;i++) if(U>>i&1){ss+=W[i];hh++;} ss%=M;
        for(int tt=-(Lr-hh); tt<=Lr-hh; tt++){ int z=(int)(((ss+tt)%M+M)%M); int c=hh+(tt<0?-tt:tt); if(c<D0[z]) D0[z]=c; } }
      int *Dp[4]={D0,D1,D2,D3};
      for(int d=1;d<4;d++) for(int z=0;z<M;z++){ int b=Dp[d-1][z]; for(int i=0;i<R;i++){ int v=Dp[d-1][(int)(((long)z-2L*W[i])%M+2L*M)%M]; if(v+2<b) b=v+2; } Dp[d][z]=b; }
      setmem(W,R,1); int p2=0; for(int i=0;i<R;i++) if(mem[(W[i]+2)%M]) p2++; setmem(W,R,0); int pc=p2?1:0;
      for(int z=0;z<M;z++){ if(D[z]>Lr) nH++; for(int d=0;d<4;d++) if(Dp[d][z]>Lr) nK[d]++; }
      kcnt[pc]++; if(nH) holed[pc]++; for(int d=0;d<4;d++) if(nK[d]!=nH) kfail[pc][d]++;
      for(int z=0;z<M;z++) if(D[z]>Lr && D[(int)(((2*sg-z)%M+M)%M)]>R){ rhpts++; int x=(int)(((z-sg)%M+M)%M), ok=0; int A[65]; A[0]=0; for(int i=0;i<R;i++) A[i+1]=W[i];
        for(int a=0;a<=R && !ok;a++) for(int b=a+1;b<=R;b++) if((A[a]+A[b])%M==(2*x)%M){ok=1;break;} rhmid+=ok; } }
    if(getenv("PIG")){ /* pigeonhole filter (Lemma PH): some j with |P_j| + |P_{R+2-j}| > M ? */
      static int Pc[64]; memset(Pc,0,sizeof Pc); for(int z=0;z<M;z++){ int d=D[z]<63?D[z]:63; Pc[d]++; } for(int j=1;j<64;j++) Pc[j]+=Pc[j-1];
      int ok=0; for(int j=1;j<=R+1;j++) if(Pc[j]+Pc[R+2-j]>M){ok=1;break;}
      if(!ok){ setmem(W,R,1); int p2=0; for(int i=0;i<R;i++) if(mem[(W[i]+2)%M]) p2++; setmem(W,R,0);
        printf("PIGFAIL p2=%d holes=%d W0=",p2,M-Pc[R+2]); for(int i=0;i<R;i++)printf(" %d",W[i]); printf("\n"); } }
    if(E){ withE++; Etot+=E; printf("LEGAL E=%d W0=",E); for(int i=0;i<R;i++)printf(" %d",W[i]); printf("\n"); }
    /* move */
    int i=rand()%R; int V[64],r=0; for(int j=0;j<R;j++) if(j!=i) V[r++]=W[j];
    bfs(V,r); setmem(V,r,1); int nc=0; for(int x=0;x<M;x++) if(x!=W[i] && legal(V,r,x) && !newap(V,r,x)) cand[nc++]=x; setmem(V,r,0);
    if(nc){ V[r++]=cand[rand()%nc]; memcpy(W,V,sizeof(int)*R); moves++; } else stuck++;
  }
  printf("n=%d M=%d y=%d r=%d steps=%ld moves=%ld distinct prefixes=%ld prefixes-with-legal-x=%ld total-legal=%ld\ndiameter:",n,M,y,R,steps,moves,nseen,withE,Etot);
  for(int i=0;i<64;i++) if(dh[i]) printf(" %d:%ld",i,dh[i]); printf("\nholed prefixes (p2=0 / p2>=1): %ld / %ld of %ld / %ld;  K_d != H for d=0..3, p2=0: %ld %ld %ld %ld; p2>=1: %ld %ld %ld %ld;  RH points %ld, midpoint form %ld",
    holed[0],holed[1],kcnt[0],kcnt[1],kfail[0][0],kfail[0][1],kfail[0][2],kfail[0][3],kfail[1][0],kfail[1][1],kfail[1][2],kfail[1][3],rhpts,rhmid);
  printf("\nlast W0:"); for(int i=0;i<R;i++)printf(" %d",W[i]); printf("\n"); return 0; }
