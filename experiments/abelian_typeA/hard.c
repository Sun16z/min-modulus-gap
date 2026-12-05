// List (C, O) at modulus M that have no parity-even {-1,0,1}-relation (need a single 2), with stats.
#include <stdio.h>
#include <stdlib.h>
int n, M; int C[10]; long long nhard, nall; int printed;
long long anchorColor[2], anchorIdx[10];
int sumv(int*d){ long s=0; for(int i=0;i<n;i++) s+=(long)d[i]*C[i]; return (int)(((s%M)+M)%M); }
int d[10];
int type0killer(unsigned O){ // enumerate d in {-1,0,1}^n, sum 0, nonzero
  int tot=1; for(int i=0;i<n;i++) tot*=3;
  for(int code=1;code<tot;code++){ int t=code, s=0, p=0; for(int i=0;i<n;i++){ d[i]=t%3-1; t/=3; s+=d[i]; if(O>>i&1) p+=d[i]; } if(s) continue; if(p&1) continue; { int nz=0; for(int i=0;i<n;i++) if(d[i]) nz=1; if(!nz) continue; } if(sumv(d)==0) return 1; } return 0; }
void leaf(void){
  for(unsigned O=1;O<(1u<<n);O++){ int pc=__builtin_popcount(O); if(pc<2||pc>n-2||(O&1)) continue; nall++;
    if(type0killer(O)) continue; nhard++;
    // type-1 killers: 2 at a, rest in {-1,0,1}
    int tot=1; for(int i=0;i<n;i++) tot*=3;
    int found=0;
    for(int a=0;a<n;a++) for(int code=0;code<tot;code++){ int t=code,s=0,p=0,ok=1; for(int i=0;i<n;i++){ d[i]=t%3-1; t/=3; } if(d[a]!=1) continue; d[a]=2;
      for(int i=0;i<n;i++){ s+=d[i]; if(O>>i&1) p+=d[i]; } if(s||(p&1)) continue; if(sumv(d)) continue;
      found++; anchorColor[(O>>a)&1]++;
      if(printed<12){ printf("C="); for(int i=0;i<n;i++) printf("%d%s ",C[i],(O>>i&1)?"o":"e"); printf(" killer d="); for(int i=0;i<n;i++) printf("%d ",d[i]); printf("\n"); }
    }
    if(printed<12) printed++;
  } }
void rec(int k,int last){ if(k==n){ leaf(); return; } for(int x=last+1;x<M;x++){ C[k]=x; rec(k+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); M=atoi(argv[2]); C[0]=0; rec(1,0);
  printf("n=%d M=%d balanced pairs=%lld needing a 2: %lld; type-1 killers by anchor colour: even %lld odd %lld\n",n,M,nall,nhard,anchorColor[0],anchorColor[1]); }
