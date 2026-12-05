// Valid s-tuples with no order-2 differences in G = Z/m1 x ... x Z/mr (0 in the tuple).
// Usage: ./gen s m1 m2 ...
#include <stdio.h>
#include <stdlib.h>
int s, r, mods[6], NG, NX; int X[40000][12]; int el[12]; int coord[4096][6];
long long found=0;
void gen(int i,int left,int*cur){ if(i==s-1){cur[i]=left; int ok=0; for(int j=0;j<s;j++) if(cur[j]!=1) ok=1; if(ok){ for(int j=0;j<s;j++) X[NX][j]=cur[j]; NX++;} return;} for(int c=0;c<=left;c++){cur[i]=c; gen(i+1,left-c,cur);} }
int two_tors_diff(int a,int b){ int z=1; for(int k=0;k<r;k++){ int d=((coord[a][k]-coord[b][k])%mods[k]+mods[k])%mods[k]; if((2*d)%mods[k]) z=0; } return z; }
int valid(){ int tot[6]; for(int k=0;k<r;k++){ tot[k]=0; for(int i=0;i<s;i++) tot[k]+=coord[el[i]][k]; tot[k]%=mods[k]; }
  for(int q=0;q<NX;q++){ int eq=1; for(int k=0;k<r&&eq;k++){ long v=0; for(int i=0;i<s;i++) v+=(long)X[q][i]*coord[el[i]][k]; if(v%mods[k]!=tot[k]) eq=0; } if(eq) return 0; } return 1; }
void rec(int k,int last){ if(k==s){ if(valid()){ found++; if(found<=3){ printf("valid:"); for(int i=0;i<s;i++){ printf(" ("); for(int j=0;j<r;j++) printf("%d%s",coord[el[i]][j],j<r-1?",":""); printf(")"); } printf("\n"); } } return; }
  for(int x=last+1;x<NG;x++){ int ok=1; for(int i=0;i<k;i++) if(two_tors_diff(x,el[i])){ok=0;break;} if(!ok) continue; el[k]=x; rec(k+1,x);} }
int main(int argc,char**argv){ s=atoi(argv[1]); r=argc-2; NG=1; for(int k=0;k<r;k++){ mods[k]=atoi(argv[2+k]); NG*=mods[k]; }
  for(int g=0;g<NG;g++){ int t=g; for(int k=r-1;k>=0;k--){ coord[g][k]=t%mods[k]; t/=mods[k]; } }
  int cur[12]; gen(0,s,cur); el[0]=0; rec(1,0);
  printf("s=%d G=",s); for(int k=0;k<r;k++) printf("Z%d%s",mods[k],k<r-1?"x":""); printf(" |G|=%d found=%lld (2^s-2=%d)\n",NG,found,(1<<s)-2); }
