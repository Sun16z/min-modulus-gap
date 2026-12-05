// List n-sets C of Z/M (0 in C) whose short-relation parity system is consistent, and test whether
// C minus the singleton colour b is an affine image of the binary set {1,2,...,2^(n-2)} mod M.
#include <stdio.h>
#include <stdlib.h>
int n, M; int C[12]; int d[12]; unsigned W[100000]; int nw;
long long ncons, nbin, nall; int printed;
void collect(void){ nw=0; int tot=1; for(int i=0;i<n;i++) tot*=3;
  for(int code=0;code<tot;code++){ int t=code,s=0; for(int i=0;i<n;i++){ d[i]=t%3-1; t/=3; s+=d[i]; }
    unsigned w=0; for(int i=0;i<n;i++) if(d[i]) w|=1u<<i;
    if(s==0 && w){ long v=0; for(int i=0;i<n;i++) v+=(long)d[i]*C[i]; if(((v%M)+M)%M==0) W[nw++]=w; }
    if(s==-1) for(int a=0;a<n;a++) if(d[a]==1){ long v=0; for(int i=0;i<n;i++) v+=(long)d[i]*C[i]; v+=C[a]; if(((v%M)+M)%M==0) W[nw++]=w&~(1u<<a); } } }
int isAffineBinary(int*S,int k){ // S has k elements; is S = u*{1,2,..,2^(k-1)} + t for unit u, some t?
  for(int i=0;i<k;i++) for(int j=0;j<k;j++) if(i!=j){ // try S[i] = u + t, S[j] = 2u + t
    int u=((S[j]-S[i])%M+M)%M; int t=((S[i]-u)%M+M)%M; int ok=1;
    int pw=1; for(int e=0;e<k&&ok;e++){ int val=(int)(((long)u*pw+t)%M); int f=0; for(int q=0;q<k;q++) if(S[q]==val) f=1; if(!f) ok=0; pw=pw*2%M; }
    if(ok) return 1; }
  return 0; }
void leaf(void){ collect(); nall++;
  for(unsigned f=2; f<(1u<<n); f+=2){ int ok=1; for(int k=0;k<nw&&ok;k++) if(!(__builtin_popcount(f&W[k])&1)) ok=0; if(!ok) continue;
    // consistent; f is a solution
    ncons++; int wt=__builtin_popcount(f); unsigned g=f; if(wt>n-wt) g=((1u<<n)-1)^f;
    int b=__builtin_ctz(g); int S[12],k=0; for(int i=0;i<n;i++) if(i!=b) S[k++]=C[i];
    int ab=isAffineBinary(S,k); if(ab) nbin++;
    if(!ab && printed<10){ printed++; printf("non-binary consistent: C="); for(int i=0;i<n;i++) printf(" %d",C[i]); printf(" solution f=%x\n",f); }
  } }
void rec(int k,int last){ if(k==n){ leaf(); return; } for(int x=last+1;x<M;x++){ C[k]=x; rec(k+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); M=atoi(argv[2]); C[0]=0; rec(1,0);
  printf("n=%d M=%d sets=%lld solutions=%lld of which C\\{b} affine binary: %lld\n",n,M,nall,ncons,nbin); }
