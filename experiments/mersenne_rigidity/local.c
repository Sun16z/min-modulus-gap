// Per-anchor test.  At anchor a collect the anchored-cube collision relations (both signs when k <= 1, since then
// the relation has entries in {-1,0,1}).  "local-clean": their negative supports pairwise intersect (antipodes aside).
// "local+": same with AP and QUAD relations added.  Count anchors that are clean but still have a short collision.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,M,h,C[12],inC[1024]; long long anchors, nearperf, clean, cleanShort, plus, plusShort, setsAllPlus, setsSomePlusShort;
#define MAXR 4096
signed char R[MAXR][12]; unsigned NM[MAXR]; int nr, base;
void add(signed char *v){ if(nr>=MAXR) return; memcpy(R[nr],v,n); unsigned m=0; for(int i=0;i<n;i++) if(v[i]<0) m|=1u<<i; NM[nr]=m; nr++; }
int isneg(int i,int j){ for(int t=0;t<n;t++) if(R[i][t]!=-R[j][t]) return 0; return 1; }
int pairwise(int from){ for(int i=0;i<nr;i++) for(int j=(i+1>from?i+1:from);j<nr;j++) if(!(NM[i]&NM[j])&&!isneg(i,j)) return 0; return 1; }
int head[1024], nxt[1<<12];
void leaf(void){ signed char v[12]; int m=n-1; int allplus=1, someps=0;
  // global AP / QUAD first
  nr=0;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ int y=inC[(int)((long)(C[i]+C[j])*h%M)]; if(y>=0){ memset(v,0,n); v[y]=2; v[i]=v[j]=-1; add(v);} }
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) for(int c=a+1;c<n;c++) for(int d=c+1;d<n;d++){ if(c==b||d==b) continue;
    if((C[a]+C[b]-C[c]-C[d])%M==0){ memset(v,0,n); v[a]=v[b]=1; v[c]=v[d]=-1; add(v); for(int i=0;i<n;i++) v[i]=-v[i]; add(v);} }
  base=nr;
  for(int a=0;a<n;a++){ anchors++; nr=base; int idx[12],k=0,shortc=0; for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
    for(int r=0;r<M;r++) head[r]=-1;
    for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]; int val=((s%M)+M)%M;
      for(int P=head[val];P>=0;P=nxt[P]){ unsigned S=P&~U,T=U&~P; int ss=__builtin_popcount(S),tt=__builtin_popcount(T);
        if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
        if(!(tt==0&&ss>=m-1)) shortc=1;
        memset(v,0,n); for(int j=0;j<m;j++){ if(T>>j&1) v[idx[j]]=1; if(S>>j&1) v[idx[j]]=-1; } v[a]=ss-tt; add(v);
        if(ss-tt<=1){ for(int i=0;i<n;i++) v[i]=-v[i]; add(v);} }
      nxt[U]=head[val]; head[val]=U; }
    if(!shortc) nearperf++;
    // local clean: only cube relations among themselves
    int c1=1; for(int i=base;i<nr&&c1;i++) for(int j=i+1;j<nr;j++) if(!(NM[i]&NM[j])&&!isneg(i,j)){c1=0;break;}
    if(c1){ clean++; if(shortc) cleanShort++; }
    int c2=pairwise(0); if(c2){ plus++; if(shortc){ plusShort++; someps=1; } } else allplus=0; }
  if(someps) setsSomePlusShort++; }
void rec(int k,int last){ if(k==n){ for(int i=0;i<n;i++) inC[C[i]]=i; leaf(); for(int i=0;i<n;i++) inC[C[i]]=-1; return;} for(int x=last+1;x<M;x++){C[k]=x;rec(k+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); M=(1<<(n-1))-1; h=(M+1)/2; for(int i=0;i<M;i++) inC[i]=-1; C[0]=0; rec(1,0);
  printf("n=%d: anchors %lld | near-perfect %lld | cube-only clean %lld (with short collision %lld) | clean incl. AP/QUAD %lld (with short %lld; sets with such an anchor %lld)\n",
   n,anchors,nearperf,clean,cleanShort,plus,plusShort,setsSomePlusShort); }
