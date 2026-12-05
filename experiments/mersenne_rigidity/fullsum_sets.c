// n-sets C of Z/M (0 in C) such that every anchor c in C has a "full" or "near-full" anchored
// relation: n*c = sigma, or (n-1)*c + b = sigma for some b in C \ {c}  (sigma = sum C).
#include <stdio.h>
#include <stdlib.h>
int n, M; int C[12]; long long cnt, total;
void leaf(void){ long s=0; for(int i=0;i<n;i++) s+=C[i]; int sig=s%M; total++;
  for(int i=0;i<n;i++){ int c=C[i]; int ok=((long)n*c%M==sig); for(int j=0;j<n&&!ok;j++) if(j!=i && ((long)(n-1)*c+C[j])%M==sig) ok=1; if(!ok) return; }
  cnt++; if(cnt<=20){ printf("C="); for(int i=0;i<n;i++) printf(" %d",C[i]); printf("  sigma=%d\n",sig); } }
void rec(int k,int last){ if(k==n){ leaf(); return; } for(int x=last+1;x<M;x++){ C[k]=x; rec(k+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); M=atoi(argv[2]); C[0]=0; rec(1,0); printf("n=%d M=%d: %lld of %lld sets\n",n,M,cnt,total); }
