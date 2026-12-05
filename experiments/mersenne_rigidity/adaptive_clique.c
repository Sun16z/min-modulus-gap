// C version of adaptive_clique.py (one-level adaptive packing for balanced lifts).
// Usage: ./adaptive_clique n e R M J
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int n, e, R, MOD, J, target;
int NP; int (*pts)[10];
int W; uint64_t *adj; // NP x W words
static int gcd(int a,int b){ if(a<0)a=-a; if(b<0)b=-b; while(b){int t=a%b;a=b;b=t;} return a; }
int okw(const int*w){ int mn=99,mx=-99,l1=0,par=0; for(int i=0;i<n;i++){ if(w[i]<mn)mn=w[i]; if(w[i]>mx)mx=w[i]; l1+=abs(w[i]); if(i>=e) par+=w[i]; }
  if(!(mn>=-1||mx<=1)) return 0; if(((par%2)+2)%2==0) return 1; return l1==2; }
int forbidden(const int*d){ int g=0,nz=0; for(int i=0;i<n;i++){ g=gcd(g,d[i]); if(d[i]) nz=1; } if(!nz) return 1;
  for(int k=1;k<=g;k++){ if(g%k||gcd(k,MOD)!=1) continue; int w[10]; for(int i=0;i<n;i++) w[i]=d[i]/k; if(okw(w)) return 1; } return 0; }
int r[10];
int bad(const int*d){ int dd[10]; for(int j=-J;j<=J;j++){ for(int i=0;i<n;i++) dd[i]=d[i]+j*r[i]; if(forbidden(dd)) return 1; } return 0; }
static inline int popc(uint64_t x){ return __builtin_popcountll(x); }
int best; long long nodes; int found;
void bk(int size, uint64_t*P, uint64_t*X){
  if(found) return; nodes++;
  if(size>best) best=size; if(size>=target){ found=1; return; }
  int cnt=0; for(int w=0;w<W;w++) cnt+=popc(P[w]); if(cnt==0) return; if(size+cnt<=best && size+cnt<target) return;
  if(size+cnt<target) return; // cannot reach target
  // pivot: vertex in P|X maximizing |P & adj|
  int u=-1,uc=-1;
  for(int w=0;w<W;w++){ uint64_t m=P[w]|X[w]; while(m){ int b=__builtin_ctzll(m); m&=m-1; int v=w*64+b; int c=0; uint64_t*A=adj+(size_t)v*W; for(int q=0;q<W;q++) c+=popc(P[q]&A[q]); if(c>uc){uc=c;u=v;} } }
  uint64_t *A=adj+(size_t)u*W; uint64_t *P2=malloc(8*W), *X2=malloc(8*W), *cand=malloc(8*W);
  for(int w=0;w<W;w++) cand[w]=P[w]&~A[w];
  for(int w=0;w<W && !found;w++){ while(cand[w] && !found){ int b=__builtin_ctzll(cand[w]); cand[w]&=cand[w]-1; int v=w*64+b; uint64_t*Av=adj+(size_t)v*W;
      for(int q=0;q<W;q++){ P2[q]=P[q]&Av[q]; X2[q]=X[q]&Av[q]; }
      bk(size+1,P2,X2); P[w]&=~(1ULL<<b); X[w]|=1ULL<<b; } }
  free(P2); free(X2); free(cand);
}
int main(int argc,char**argv){ n=atoi(argv[1]); e=atoi(argv[2]); R=atoi(argv[3]); MOD=atoi(argv[4]); J=atoi(argv[5]); target=MOD+1;
  int cap=1; for(int i=0;i<n-1;i++) cap*=(2*R+1); pts=malloc(sizeof(int[10])*cap); NP=0; int origin=-1;
  for(int c=0;c<cap;c++){ int t=c,s=0,v[10]; for(int i=0;i<n-1;i++){ v[i]=t%(2*R+1)-R; t/=(2*R+1); s+=v[i]; } v[n-1]=-s; if(v[n-1]<-R||v[n-1]>R) continue; int z=1; for(int i=0;i<n;i++){ pts[NP][i]=v[i]; if(v[i]) z=0; } if(z) origin=NP; NP++; }
  W=(NP+63)/64; adj=malloc((size_t)NP*W*8);
  printf("n=%d e=%d R=%d M=%d J=%d: %d points, target %d\n",n,e,R,MOD,J,NP,target); fflush(stdout);
  int o=n-e;
  for(int es=0;es<e;es++) for(int et=0;es+et<e;et++) for(int os=0;os<=o;os++) for(int ot=0;os+ot<=o;ot++){
    if((os+ot)%2==0) continue; int k=es+os-et-ot; if(k<0) continue; if(k==0 && (es<et || (es==et && os<ot))) continue;
    if(es+et+os+ot==1 && k==1) continue; if(es+et+os+ot==2 && k==0) continue;
    memset(r,0,sizeof r); int idx=1; for(int i=0;i<es;i++) r[idx++]=1; for(int i=0;i<et;i++) r[idx++]=-1; idx=e; for(int i=0;i<os;i++) r[idx++]=1; for(int i=0;i<ot;i++) r[idx++]=-1; int s=0; for(int i=1;i<n;i++) s+=r[i]; r[0]=-s;
    memset(adj,0,(size_t)NP*W*8);
    for(int i=0;i<NP;i++) for(int j=i+1;j<NP;j++){ int d[10]; for(int q=0;q<n;q++) d[q]=pts[i][q]-pts[j][q]; if(bad(d)){ adj[(size_t)i*W+j/64]|=1ULL<<(j%64); adj[(size_t)j*W+i/64]|=1ULL<<(i%64); } }
    uint64_t *P=malloc(8*W),*X=calloc(W,8); memcpy(P,adj+(size_t)origin*W,8*W);
    best=0; nodes=0; found=0; bk(1,P,X); free(P); free(X);
    printf("  shape (%d,%d,%d,%d) r=[",es,et,os,ot); for(int i=0;i<n;i++) printf("%d%s",r[i],i<n-1?",":""); printf("]: %s (best %d, nodes %lld)\n", found?"OK":"FAIL", best, nodes); fflush(stdout);
  }
}
