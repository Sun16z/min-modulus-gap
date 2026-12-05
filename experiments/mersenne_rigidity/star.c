// Star case of Conjecture S.  Sets whose AP graph is a nonempty star (one edge: try both endpoints as centre)
// and that pass the centre test (every anchored collision at the centre a has k >= 1 and S containing all leaves).
// Tabulate: number of leaves l, excess at the centre, whether the centre anchor is near-perfect.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,M,h,C[12],inC[1024]; long long tab[12][64], cnt; int printed;
int head[1024], nxt[1<<12];
int centreTest(int a, unsigned L, int *excess, int *shortc){ int m=n-1, idx[12],k=0,pos[12]; for(int i=0;i<n;i++) if(i!=a){pos[i]=k; idx[k++]=i;}
  unsigned LL=0; for(int i=0;i<n;i++) if(L>>i&1) LL|=1u<<pos[i];
  for(int r=0;r<M;r++) head[r]=-1; int img=0; *shortc=0;
  for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]; int val=((s%M)+M)%M;
    if(head[val]<0) img++;
    for(int P=head[val];P>=0;P=nxt[P]){ unsigned S=P&~U,T=U&~P; int ss=__builtin_popcount(S),tt=__builtin_popcount(T);
      if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
      if(ss==tt || (S&LL)!=LL) return 0; if(!(tt==0&&ss>=m-1)) *shortc=1; }
    nxt[U]=head[val]; head[val]=U; }
  *excess=(1<<m)-img; return 1; }
void leaf(void){
  int ex_[66],ez[66],ne=0;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(inC[(int)((long)(C[i]+C[j])*h%M)]>=0){ex_[ne]=i;ez[ne]=j;ne++;}
  if(!ne) return;
  for(int p=0;p<ne;p++) for(int q=p+1;q<ne;q++) if(ex_[p]!=ex_[q]&&ex_[p]!=ez[q]&&ez[p]!=ex_[q]&&ez[p]!=ez[q]) return;
  int cand[2], nc=0; unsigned lm[2];
  if(ne==1){ cand[0]=ex_[0]; lm[0]=1u<<ez[0]; cand[1]=ez[0]; lm[1]=1u<<ex_[0]; nc=2; }
  else { int c2[12]={0}; for(int p=0;p<ne;p++){c2[ex_[p]]++;c2[ez[p]]++;} int a=-1; for(int i=0;i<n;i++) if(c2[i]==ne) a=i; if(a<0) return;
    cand[0]=a; lm[0]=0; for(int p=0;p<ne;p++) lm[0]|=1u<<(ex_[p]==a?ez[p]:ex_[p]); nc=1; }
  for(int t=0;t<nc;t++){ int e,sc; if(centreTest(cand[t],lm[t],&e,&sc)){ cnt++; int l=__builtin_popcount(lm[t]); tab[l][e<63?e:63]++;
      if(printed<12 && sc){ printed++; printf("star pass: C="); for(int i=0;i<n;i++) printf(" %d",C[i]); printf("  centre %d leaves",C[cand[t]]); for(int i=0;i<n;i++) if(lm[t]>>i&1) printf(" %d",C[i]); printf("  excess %d\n",e);} } } }
void rec(int k,int last){ if(k==n){ for(int i=0;i<n;i++) inC[C[i]]=i; leaf(); for(int i=0;i<n;i++) inC[C[i]]=-1; return;} for(int x=last+1;x<M;x++){C[k]=x;rec(k+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); M=(1<<(n-1))-1; h=(M+1)/2; for(int i=0;i<M;i++) inC[i]=-1; C[0]=0; rec(1,0);
  printf("n=%d: (set, centre) pairs passing the centre test: %lld\n  leaves l : excess histogram\n",n,cnt);
  for(int l=0;l<12;l++){ int any=0; for(int e=0;e<64;e++) if(tab[l][e]) any=1; if(!any) continue; printf("  l=%d:",l); for(int e=0;e<64;e++) if(tab[l][e]) printf(" e%d:%lld",e,tab[l][e]); printf("\n"); } }
