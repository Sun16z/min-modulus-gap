// Random AP-free QUAD-free n-sets mod M=2^(n-1)-1: shape of the best Rule-1 pair.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,M,C[14],inC[8192];
#define MR 20000
signed char L[MR][14]; unsigned LN[MR]; int nl; 
int head[8192], nxt[1<<14];
static unsigned long long rs=0x9E3779B97F4A7C15ULL; static unsigned long long rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
int md(long x){ x%=M; return x<0?x+M:x; }
// hash dedupe
#define HS 65536
int hh[HS], hn[MR];
unsigned hv(signed char*v){ unsigned h=2166136261u; for(int i=0;i<n;i++){ h^=(unsigned char)v[i]; h*=16777619u; } return h&(HS-1); }
void addrel(signed char*v){ unsigned h=hv(v); for(int q=hh[h];q>=0;q=hn[q]) if(!memcmp(L[q],v,n)) return; if(nl>=MR) return; memcpy(L[nl],v,n); unsigned m=0; for(int i=0;i<n;i++) if(v[i]<0) m|=1u<<i; LN[nl]=m; hn[nl]=hh[h]; hh[h]=nl; nl++; }
void collect(int a){ int m=n-1, idx[14],k=0; signed char v[14]; for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
  for(int r=0;r<M;r++) head[r]=-1;
  for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]; int val=md(s);
    for(int P=head[val];P>=0;P=nxt[P]){ unsigned S=P&~U,T=U&~P; int ss=__builtin_popcount(S),tt=__builtin_popcount(T);
      if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
      memset(v,0,n); for(int j=0;j<m;j++){ if(T>>j&1) v[idx[j]]=1; if(S>>j&1) v[idx[j]]=-1; } v[a]=ss-tt;
      addrel(v); if(ss-tt<=1){ for(int i=0;i<n;i++) v[i]=-v[i]; addrel(v);} }
    nxt[U]=head[val]; head[val]=U; } }
int isneg(signed char *x, signed char *y){ for(int t=0;t<n;t++) if(x[t]!=-y[t]) return 0; return 1; }
int tcode(signed char*r){ int mc=0,np=0,nn=0; for(int i=0;i<n;i++){ if(r[i]>0){np++; if(r[i]>mc) mc=r[i];} if(r[i]<0) nn++; } return mc*100+np*10+nn; }
int sidon(void){ for(int i=0;i<n;i++) for(int j=i;j<n;j++) for(int a=0;a<n;a++) for(int b=a;b<n;b++){ if(i==a&&j==b) continue; if(md(C[i]+C[j])==md(C[a]+C[b])) return 0; } return 1; }
int main(int argc,char**argv){ n=atoi(argv[1]); M=(1<<(n-1))-1; int T=atoi(argv[2]); if(argc>3) rs+=atoi(argv[3]);
  long hist_minN[20]={0}, hist_best[40]={0}, exist_ok=0, nopair=0; long bestt[1000]={0};
  for(int t=0;t<T;t++){
    int N0=n; int k=0, tries=0; while(k<N0){ if(++tries>20000){k=0;tries=0;} C[k]=rnd()%M; int ok=1; for(int i=0;i<k;i++) if(C[i]==C[k]) ok=0; if(!ok) continue; n=k+1; int s=sidon(); n=N0; if(s) k++; }
    nl=0; for(int i=0;i<HS;i++) hh[i]=-1; for(int a=0;a<n;a++) collect(a);
    int minN=99; for(int q=0;q<nl;q++){ int s=__builtin_popcount(LN[q]); if(s<minN) minN=s; } hist_minN[minN]++;
    int best=99, bt1=0,bt2=0; int eok=0;
    for(int p=0;p<nl;p++){ int sp=__builtin_popcount(LN[p]); for(int q=p+1;q<nl;q++) if(!(LN[p]&LN[q]) && !isneg(L[p],L[q])){ int sq=__builtin_popcount(LN[q]); int s=sp>sq?sp:sq; if(s<best){best=s; bt1=tcode(L[p]); bt2=tcode(L[q]);} if(sp==minN||sq==minN) eok=1; } }
    if(best==99){ nopair++; printf("NO PAIR:"); for(int i=0;i<n;i++) printf(" %d",C[i]); printf("\n"); continue; }
    hist_best[best]++; exist_ok+=eok; if(bt1>bt2){int x=bt1;bt1=bt2;bt2=x;} if(bt1<1000) bestt[bt1]++;
  }
  printf("n=%d M=%d samples %d nopair %ld\n min|N| hist:",n,M,T,nopair); for(int i=0;i<20;i++) if(hist_minN[i]) printf(" %d:%ld",i,hist_minN[i]);
  printf("\n best pair max|N| hist:"); for(int i=0;i<40;i++) if(hist_best[i]) printf(" %d:%ld",i,hist_best[i]);
  printf("\n some min-|N| relation has a partner: %ld\n",exist_ok); }
