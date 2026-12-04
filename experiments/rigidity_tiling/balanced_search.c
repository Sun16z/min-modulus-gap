// Count canonical valid n-sets in Z/N (N <= 320), optionally only "case A" sets
// (no two elements differ by N/2). Normal form as in MinModulusGapC7Defs: g = min gcd root,
// unit root with canonical third point. Usage: ./casea n N caseA(0/1)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W 9
typedef struct { uint64_t w[W]; } B;
static int N, n, G, CASEA, NW; static long long nodes, found; static int S[16]; static int inv[600];
static B MASK;
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static B bz(void){ B r; memset(&r,0,sizeof r); return r; }
static B bor(B a,B b){ for(int i=0;i<W;i++) a.w[i]|=b.w[i]; return a; }
static B band(B a,B b){ for(int i=0;i<W;i++) a.w[i]&=b.w[i]; return a; }
static B shl(B a,int k){ B r=bz(); int q=k/64,s=k%64; for(int i=W-1;i>=0;i--){ int j=i-q; if(j<0) continue; uint64_t v=a.w[j]<<s; if(s&&j-1>=0) v|=a.w[j-1]>>(64-s); r.w[i]=v;} return r; }
static B shr(B a,int k){ B r=bz(); int q=k/64,s=k%64; for(int i=0;i<W;i++){ int j=i+q; if(j>=W) continue; uint64_t v=a.w[j]>>s; if(s&&j+1<W) v|=a.w[j+1]<<(64-s); r.w[i]=v;} return r; }
static B rot(B b,int k){ k%=N; if(!k) return b; return band(bor(shl(b,k),shr(b,N-k)),MASK); }
static int has(B b,int r){ r%=N; if(r<0) r+=N; return (b.w[r/64]>>(r%64))&1; }
static B bit(int r){ B b=bz(); b.w[r/64]|=1ULL<<(r%64); return b; }
static int nonCanon(int m){ if (G != 1) return 0; int c=S[2];
  for(int i=0;i<m;i++) for(int j=0;j<m;j++) if(i!=j){ int d=((S[j]-S[i])%N+N)%N; if(!inv[d]) continue;
    for(int k=0;k<m;k++) if(k!=i&&k!=j){ int z=(int)(((long)((S[k]-S[i])%N+N)%N*inv[d])%N); if(z>=2&&z<c) return 1; } }
  return 0; }
static int pruned(int m,int T,int x,B*Sig){
  if (CASEA && N%2==0) for(int i=0;i<m;i++) if(((x-S[i])%N+N)%N==N/2) return 1;
  for(int t=0;t<=m+1;t++){ if(t==1) continue; if(has(Sig[m+1-t],T+x-t*x)) return 1; }
  for(int i=0;i<m;i++) if(gcd(((x-S[i])%N+N)%N,N)<G) return 1;
  S[m]=x; if(m+1>=3 && nonCanon(m+1)) return 1;
  return 0; }
static void ext(B*Sig,int x,B*Nw){ for(int j=0;j<=n;j++){ B a=bz(); for(int t=0;t<=j;t++) a=bor(a,rot(Sig[j-t],(t*x)%N)); Nw[j]=a; } }
static void rec(int m,int last,int T,B*Sig){
  B Nw[16];
  for(int x=last+1;x<N;x++){ nodes++;
    if(pruned(m,T,x,Sig)) continue;
    if(m+1==n){ int ev=(x%2==0); for(int i=0;i<m;i++) ev+=(S[i]%2==0); int od=n-ev; if((ev<od?ev:od)<2) continue; if(!found){ fprintf(stderr,"N=%d example:",N); for(int i=0;i<m;i++) fprintf(stderr," %d",S[i]); fprintf(stderr," %d\n",x);} found++; continue; }
    S[m]=x; ext(Sig,x,Nw); rec(m+1,x,(T+x)%N,Nw); }
}
int main(int argc,char**argv){
  n=atoi(argv[1]); N=atoi(argv[2]); CASEA=atoi(argv[3]);
  MASK=bz(); for(int r=0;r<N;r++) MASK=bor(MASK,bit(r));
  for(int d=0;d<N;d++){ inv[d]=0; if(gcd(d,N)==1) for(int e=1;e<N;e++) if((long)d*e%N==1){inv[d]=e;break;} }
  B s0[16],s1[16];
  for(int j=0;j<=n;j++) s0[j]=bit(0);
  nodes=found=0;
  for(G=1;G<N;G++){ if(N%G) continue;
    if (CASEA && N%2==0 && G==N/2) continue;
    S[0]=0; S[1]=G; ext(s0,G,s1);
    rec(2,G,G%N,s1); }
  printf("BAL n=%d N=%d caseA=%d nodes=%lld valid_canonical=%lld\n",n,N,CASEA,nodes,found);
}
