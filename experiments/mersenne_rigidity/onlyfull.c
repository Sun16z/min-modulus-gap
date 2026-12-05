// For n-sets C of Z/M (0 in C): at each anchor c, list the collisions of the anchored cube
// {sum_{U}(x - c) : U subset of C\{c}} (reduced to disjoint pairs, as relation vectors) and test
// whether every collision is a full / near-full sum (T empty, |S| >= n-2, up to sign).
// Count sets where this holds at every anchor ("residual"), and at how many anchors it holds.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n, M; int C[12]; long long hist[13], total; int printed;
int val[1<<12]; int first[1<<14];
int anchorOK(int a){ // 1 if all collisions at anchor a are (near-)full
  int m=n-1, idx[12], k=0; for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
  for(int r=0;r<M;r++) first[r]=-1;
  for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]; int v=((s%M)+M)%M;
    if(first[v]<0){ first[v]=U; continue; }
    // collision first[v] vs U; reduce to disjoint S,T
    unsigned P=first[v], S=P&~U, T=U&~P; int ss=__builtin_popcount(S), tt=__builtin_popcount(T);
    if(ss<tt){ unsigned x=S; S=T; T=x; int y=ss; ss=tt; tt=y; }
    if(!(T==0 && ss>=n-2)) return 0;
    // note: a third point with the same value would also be compared only to the first; fine for detecting non-(near-)full pairs
  }
  return 1; }
void leaf(void){ total++; int c=0; for(int a=0;a<n;a++) c+=anchorOK(a); hist[c]++;
  if(c==n && printed<10){ printed++; printf("all anchors (near-)full only: C="); for(int i=0;i<n;i++) printf(" %d",C[i]); printf("\n"); } }
void rec(int k,int last){ if(k==n){ leaf(); return; } for(int x=last+1;x<M;x++){ C[k]=x; rec(k+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); M=atoi(argv[2]); C[0]=0; rec(1,0);
  printf("n=%d M=%d sets=%lld; number of anchors whose collisions are all (near-)full:",n,M,total); for(int i=0;i<=n;i++) if(hist[i]) printf(" %d:%lld",i,hist[i]); printf("\n"); }
