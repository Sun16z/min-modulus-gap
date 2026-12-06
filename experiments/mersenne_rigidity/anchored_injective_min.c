// Minimum N such that Z/N has a k-set (containing 0) all of whose anchored cubes are injective.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int k,N,C[16]; char seen[1<<16]; long cnt;
int ok_anchor(int kk,int a){ // anchored cube of first kk elements at index a injective?
  int m=kk-1, idx[16],j=0; for(int i=0;i<kk;i++) if(i!=a) idx[j++]=i;
  static int stamp[1<<16]; static int st=0; st++;
  for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int q=0;q<m;q++) if(U>>q&1) s+=C[idx[q]]-C[a]+N; int v=s%N; if(stamp[v]==st) return 0; stamp[v]=st; }
  return 1; }
int okall(int kk){ for(int a=0;a<kk;a++) if(!ok_anchor(kk,a)) return 0; return 1; }
int rec(int i,int last){ if(i==k){ cnt++; return 1; } for(int x=last+1;x<N;x++){ C[i]=x; if(okall(i+1)){ if(rec(i+1,x)) return 1; } } return 0; }
int main(int argc,char**argv){ k=atoi(argv[1]); int N0=argc>2?atoi(argv[2]):2;
  for(N=N0;;N++){ C[0]=0; if(rec(1,0)){ printf("k=%d: min N = %d, example:",k,N); for(int i=0;i<k;i++) printf(" %d",C[i]); printf("   (2^(k-1)=%d, (2^(k+1)-1)/3=%d)\n",1<<(k-1),((1<<(k+1))-1)/3); return 0; } } }
