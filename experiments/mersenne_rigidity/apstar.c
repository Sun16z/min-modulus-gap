// Re-check of the 3-AP "star" test proposed by Codex.
// edges: {x,z} with midpoint (x+z)/2 in C. Two disjoint edges or a triangle => no valid colouring.
// star centre a (or each endpoint of a single edge): every anchored collision at a, written
// 1_T + k e_a - 1_S (k = |S|-|T| >= 0), must have k > 0 and S containing every leaf.
#include <stdio.h>
#include <stdlib.h>
int n,M,h,C[12],inC[1024]; long long tot,apfree,pass,excl; int quiet;
int anchorFails(int a, unsigned leafmask){ // leafmask over indices; returns 1 if some collision violates
  int idx[12],k=0,pos[12]; for(int i=0;i<n;i++) if(i!=a){pos[i]=k; idx[k++]=i;}
  unsigned L=0; for(int i=0;i<n;i++) if(leafmask>>i&1) L|=1u<<pos[i];
  int m=n-1; static int val[1<<12];
  for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]; val[U]=((s%M)+M)%M; }
  for(unsigned P=0;P<(1u<<m);P++) for(unsigned U=P+1;U<(1u<<m);U++) if(val[P]==val[U]){
    unsigned S=P&~U,T=U&~P; int ss=__builtin_popcount(S),tt=__builtin_popcount(T);
    if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
    if(ss==tt) return 1; if((S&L)!=L) return 1; }
  return 0; }
void leaf(void){ tot++;
  int ex[66],ez[66],ne=0;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ int mid=(int)((long)(C[i]+C[j])*h%M); if(inC[mid]>=0){ex[ne]=i;ez[ne]=j;ne++;} }
  if(ne==0){ apfree++; return; }
  for(int p=0;p<ne;p++) for(int q=p+1;q<ne;q++){ if(ex[p]!=ex[q]&&ex[p]!=ez[q]&&ez[p]!=ex[q]&&ez[p]!=ez[q]){excl++;return;} }
  // pairwise intersecting: star or triangle
  if(ne==1){ if(anchorFails(ex[0],1u<<ez[0])||anchorFails(ez[0],1u<<ex[0])){excl++;return;} pass++; return; }
  int cnt[12]={0}; for(int p=0;p<ne;p++){cnt[ex[p]]++;cnt[ez[p]]++;}
  int a=-1; for(int i=0;i<n;i++) if(cnt[i]==ne) a=i;
  if(a<0){ excl++; return; } // triangle
  unsigned lm=0; for(int p=0;p<ne;p++) lm|=1u<<(ex[p]==a?ez[p]:ex[p]);
  if(__builtin_popcount(lm)==n-1){excl++;return;} /* centre alone in its colour: unbalanced */
  if(anchorFails(a,lm)){excl++;return;} pass++; }
void rec(int k,int last){ if(k==n){ for(int i=0;i<M;i++) inC[i]=-1; for(int i=0;i<n;i++) inC[C[i]]=i; leaf(); return;} for(int x=last+1;x<M;x++){C[k]=x;rec(k+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); M=(1<<(n-1))-1; h=(M+1)/2; C[0]=0; rec(1,0);
  printf("n=%d M=%d: total %lld, AP-free %lld, AP & pass %lld, excluded %lld\n",n,M,tot,apfree,pass,excl); }
