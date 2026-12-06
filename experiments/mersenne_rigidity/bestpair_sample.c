// Random n-sets mod M=2^(n-1)-1 (n up to 17): smallest s such that two non-antipodal cube/AP/QUAD-free relations
// with |N| <= s have disjoint negative supports. Uses subset-sum (zeta) over masks.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,M,C[20];
#define MR 3000000
signed char (*L)[20]; unsigned *LN; int nl;
int *head, *nxt;
static unsigned long long rs=0x9E3779B97F4A7C15ULL; static unsigned long long rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
int md(long x){ x%=M; return x<0?x+M:x; }
#define HS (1<<22)
int *hh, *hn;
unsigned hv(signed char*v){ unsigned h=2166136261u; for(int i=0;i<n;i++){ h^=(unsigned char)v[i]; h*=16777619u; } return h&(HS-1); }
int find(signed char*v){ unsigned h=hv(v); for(int q=hh[h];q>=0;q=hn[q]) if(!memcmp(L[q],v,n)) return q; return -1; }
void addrel(signed char*v){ if(find(v)>=0||nl>=MR) return; unsigned h=hv(v); memcpy(L[nl],v,n); unsigned m=0; for(int i=0;i<n;i++) if(v[i]<0) m|=1u<<i; LN[nl]=m; hn[nl]=hh[h]; hh[h]=nl; nl++; }
void collect(int a){ int m=n-1, idx[20],k=0; signed char v[20]; for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
  for(int r=0;r<M;r++) head[r]=-1;
  for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]; int val=md(s);
    for(int P=head[val];P>=0;P=nxt[P]){ unsigned S=P&~U,T=U&~P; int ss=__builtin_popcount(S),tt=__builtin_popcount(T);
      if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
      memset(v,0,n); for(int j=0;j<m;j++){ if(T>>j&1) v[idx[j]]=1; if(S>>j&1) v[idx[j]]=-1; } v[a]=ss-tt;
      addrel(v); if(ss-tt<=1){ for(int i=0;i<n;i++) v[i]=-v[i]; addrel(v);} }
    nxt[U]=head[val]; head[val]=U; } }
int main(int argc,char**argv){ n=atoi(argv[1]); M=(1<<(n-1))-1; int T=atoi(argv[2]); if(argc>3) rs+=atoi(argv[3]);
  L=malloc((size_t)MR*20); LN=malloc(4*(size_t)MR); hh=malloc(4*(size_t)HS); hn=malloc(4*(size_t)MR); head=malloc(4*(size_t)M); nxt=malloc(4u<<n);
  int *g=malloc(4u<<n); long hist[24]={0}, histmin[24]={0};
  for(int t=0;t<T;t++){
    for(int k=0;k<n;){ C[k]=rnd()%M; int ok=1; for(int i=0;i<k;i++) if(C[i]==C[k]) ok=0; if(ok) k++; }
    nl=0; for(int i=0;i<HS;i++) hh[i]=-1; for(int a=0;a<n;a++) collect(a);
    int minN=99; for(int q=0;q<nl;q++){ int s=__builtin_popcount(LN[q]); if(s<minN) minN=s; } histmin[minN]++;
    int found=-1;
    for(int s=minN;s<=n&&found<0;s++){
      memset(g,0,4u<<n); for(int q=0;q<nl;q++) if(__builtin_popcount(LN[q])<=s) g[LN[q]]++;
      for(int i=0;i<n;i++) for(unsigned X=0;X<(1u<<n);X++) if(X>>i&1) g[X]+=g[X^(1u<<i)];
      unsigned full=(1u<<n)-1;
      for(int q=0;q<nl&&found<0;q++) if(__builtin_popcount(LN[q])<=s){ int cnt=g[full&~LN[q]]; signed char w[20]; for(int i=0;i<n;i++) w[i]=-L[q][i];
          int ai=find(w); if(ai>=0 && __builtin_popcount(LN[ai])<=s) cnt--; if(cnt>0) found=s; } }
    if(found<0){ printf("NO PAIR:"); for(int i=0;i<n;i++) printf(" %d",C[i]); printf("\n"); found=23; }
    hist[found]++;
  }
  printf("n=%d M=%d samples %d\n min|N|:",n,M,T); for(int i=0;i<24;i++) if(histmin[i]) printf(" %d:%ld",i,histmin[i]);
  printf("\n best pair max|N|:"); for(int i=0;i<24;i++) if(hist[i]) printf(" %d:%ld",i,hist[i]); printf("\n"); }
