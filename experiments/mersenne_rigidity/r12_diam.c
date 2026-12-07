/* diameter histogram of Cay(Z/M,{±y}∪W0) over PRE lines; also histogram of |sphere at r+2| */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c,char**v){int M=atoi(v[1]),y=atoi(v[2]);static char L[4096];int D[1100],q[1100];
 long dh[40]={0}; long last[2000]={0}; long tot=0; int R=0;
 while(fgets(L,sizeof L,stdin)){ if(strncmp(L,"PRE",3))continue; int W[64],r=0;char*p=L+3,*e;
  for(;;){long x=strtol(p,&e,10);if(e==p)break;W[r++]=x;p=e;} R=r;
  int G[66],g=0;G[g++]=y;G[g++]=M-y;for(int i=0;i<r;i++)G[g++]=W[i];
  for(int i=0;i<M;i++)D[i]=99;D[0]=0;int h=0,t=0;q[t++]=0;
  while(h<t){int u=q[h++];for(int j=0;j<g;j++){int w=(u+G[j])%M;if(D[w]==99){D[w]=D[u]+1;q[t++]=w;}}}
  int mx=0,cnt=0;for(int i=0;i<M;i++){if(D[i]>mx)mx=D[i]; if(D[i]==r+2)cnt++;}
  dh[mx<39?mx:39]++; last[cnt]++; tot++;}
 printf("M=%d y=%d r=%d prefixes=%ld\ndiameter:",M,y,R,tot);for(int i=0;i<40;i++)if(dh[i])printf(" %d:%ld",i,dh[i]);
 long s=0,sw=0;for(int i=0;i<2000;i++){s+=last[i];sw+=i*last[i];}
 printf("\nmean |sphere r+2| = %.2f, max =",(double)sw/s);for(int i=1999;i>=0;i--)if(last[i]){printf(" %d",i);break;}printf("\n");}
