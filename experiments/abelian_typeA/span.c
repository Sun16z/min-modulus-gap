// For every n-set C of Z/M (0 in C): W = { supp(P u Q) mod 2 : short relations } subset of F_2^n
// (short = entries in {-1,0,1} plus at most one 2; the 2-position is not in the support vector).
// Report rank of span(W) (max n-1, the even-weight space), whether some f has <f,w> = 1 for all w,
// and the weights of all such f (up to complement).
#include <stdio.h>
#include <stdlib.h>
int n, M; int C[12];
long long rankHist[13], consHist[13][13], nsets; // consHist[rank][min weight of a solution]
long long solWeight[13];
int d[12];
unsigned W[100000]; int nw;
void collect(void){
  nw=0; int tot=1; for(int i=0;i<n;i++) tot*=3;
  for(int code=0;code<tot;code++){ int t=code,s=0; for(int i=0;i<n;i++){ d[i]=t%3-1; t/=3; s+=d[i]; }
    unsigned w=0; for(int i=0;i<n;i++) if(d[i]) w|=1u<<i;
    // type 0
    if(s==0 && w){ long v=0; for(int i=0;i<n;i++) v+=(long)d[i]*C[i]; if(((v%M)+M)%M==0) W[nw++]=w; }
    // type 1: d[a] = 2 at a position with d[a]==1 replaced; require sum = 0 after replacement
    if(s==-1) for(int a=0;a<n;a++) if(d[a]==1){ long v=0; for(int i=0;i<n;i++) v+=(long)d[i]*C[i]; v+=C[a]; if(((v%M)+M)%M==0) W[nw++]=w&~(1u<<a); }
  }
}
void leaf(void){
  collect(); nsets++;
  // rank via Gaussian elimination
  unsigned basis[32]={0}; int r=0;
  for(int k=0;k<nw;k++){ unsigned x=W[k]; for(int b=n-1;b>=0;b--) if(x>>b&1){ if(basis[b]) x^=basis[b]; else { basis[b]=x; r++; break; } } }
  rankHist[r]++;
  // solutions f (f_0 = 0 up to complement): brute force
  int minw=99;
  for(unsigned f=0; f<(1u<<n); f+=2){ int ok=1; for(int k=0;k<nw&&ok;k++) if(!(__builtin_popcount(f&W[k])&1)) ok=0; if(ok){ int wt=__builtin_popcount(f); if(n-wt<wt) wt=n-wt; solWeight[wt]++; if(wt<minw) minw=wt; } }
  consHist[r][minw==99?12:minw]++;
}
void rec(int k,int last){ if(k==n){ leaf(); return; } for(int x=last+1;x<M;x++){ C[k]=x; rec(k+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); M=atoi(argv[2]); C[0]=0; rec(1,0);
  printf("n=%d M=%d sets=%lld\nrank of span W:",n,M,nsets); for(int i=0;i<13;i++) if(rankHist[i]) printf(" %d:%lld",i,rankHist[i]);
  printf("\nsolution colourings by weight (min(|O|,|E|)):"); for(int i=0;i<13;i++) if(solWeight[i]) printf(" %d:%lld",i,solWeight[i]);
  printf("\n(rank, min solution weight or 12=none):"); for(int r=0;r<13;r++) for(int w=0;w<13;w++) if(consHist[r][w]) printf(" (%d,%d):%lld",r,w,consHist[r][w]); printf("\n"); }
