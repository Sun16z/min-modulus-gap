// Valid n-sets (no size-n multiset other than A with the same sum) in G = Z_{m1} x ... containing 0 and an
// element h of order 3.  Count per group.  Validity: enumerate all size-n multisets of A.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int k, mods[6], G, n; int add_[200][200];
int enc(int *c){ int x=0; for(int i=0;i<k;i++) x=x*mods[i]+c[i]; return x; }
void dec(int x,int *c){ for(int i=k-1;i>=0;i--){ c[i]=x%mods[i]; x/=mods[i]; } }
int A[12]; long long found;
int target, cntSame;
void ms(int pos,int left,int s){ if(cntSame>1) return; if(pos==n-1){ int t=s; for(int j=0;j<left;j++) t=add_[t][A[pos]]; if(t==target) cntSame++; return; }
  int t=s; for(int c=0;c<=left;c++){ ms(pos+1,left-c,t); t=add_[t][A[pos]]; } }
int valid(int sz){ int save=n; n=sz; target=0; for(int i=0;i<sz;i++) target=add_[target][A[i]]; cntSame=0; ms(0,sz,0); n=save; return cntSame==1; }
void rec(int sz,int last){ if(!valid(sz)) return; if(sz==n){ found++; return; } for(int x=last+1;x<G;x++){ int dup=0; for(int i=0;i<sz;i++) if(A[i]==x) dup=1; if(dup) continue; A[sz]=x; rec(sz+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); k=argc-2; G=1; for(int i=0;i<k;i++){ mods[i]=atoi(argv[i+2]); G*=mods[i]; }
  int a[6],b[6],c[6]; for(int x=0;x<G;x++) for(int y=0;y<G;y++){ dec(x,a); dec(y,b); for(int i=0;i<k;i++) c[i]=(a[i]+b[i])%mods[i]; add_[x][y]=enc(c); }
  found=0; int h=-1;
  for(int x=1;x<G;x++){ int t=add_[add_[x][x]][x]; if(t==0){ h=x; break; } } // one order-3 element (other is -h; symmetric)
  A[0]=0; A[1]=h; // remaining elements: any, increasing, distinct from 0,h
  // enumerate subsets of size n-2 from the rest (ordered by value) with validity pruning
  rec(2,0);
  printf("n=%d G=Z",n); for(int i=0;i<k;i++) printf("%s%d",i?"xZ":"",mods[i]); printf(" (order %d): valid n-sets containing {0,h}, h of order 3: %lld\n",G,found); }
