// Per anchor: excess e_a = 2^m - |image of anchored cube|.  Is the anchor "self-killing" (its own cube relations,
// both signs when k <= 1, contain a Rule-1 pair)?  Tabulate by excess.  Also: per set, min excess over anchors.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,M,C[12]; long long tabA[300][2], tabS[300][2];
signed char R[8192][12]; unsigned NM[8192]; int nr;
void add(signed char *v){ if(nr>=8192) return; memcpy(R[nr],v,n); unsigned m=0; for(int i=0;i<n;i++) if(v[i]<0) m|=1u<<i; NM[nr]=m; nr++; }
int isneg(int i,int j){ for(int t=0;t<n;t++) if(R[i][t]!=-R[j][t]) return 0; return 1; }
int head[1024], nxt[1<<12]; char seen[1024];
void leaf(void){ int m=n-1, mine=1<<30, minek=0; signed char v[12];
  for(int a=0;a<n;a++){ nr=0; int idx[12],k=0; for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
    for(int r=0;r<M;r++){head[r]=-1;} int img=0;
    for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]; int val=((s%M)+M)%M;
      if(head[val]<0) img++;
      for(int P=head[val];P>=0;P=nxt[P]){ unsigned S=P&~U,T=U&~P; int ss=__builtin_popcount(S),tt=__builtin_popcount(T);
        if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
        memset(v,0,n); for(int j=0;j<m;j++){ if(T>>j&1) v[idx[j]]=1; if(S>>j&1) v[idx[j]]=-1; } v[a]=ss-tt; add(v);
        if(ss-tt<=1){ for(int i=0;i<n;i++) v[i]=-v[i]; add(v);} }
      nxt[U]=head[val]; head[val]=U; }
    int ex=(1<<m)-img; if(ex>299) ex=299; int kill=0;
    for(int i=0;i<nr&&!kill;i++) for(int j=i+1;j<nr;j++) if(!(NM[i]&NM[j])&&!isneg(i,j)){kill=1;break;}
    tabA[ex][kill]++; if(ex<mine){mine=ex;minek=kill;} }
  tabS[mine][0]++; }
void rec(int k,int last){ if(k==n){ leaf(); return;} for(int x=last+1;x<M;x++){C[k]=x;rec(k+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); M=(1<<(n-1))-1; C[0]=0; rec(1,0);
  printf("n=%d: excess | anchors not self-killing | self-killing | sets with this min excess\n",n);
  for(int e=0;e<300;e++) if(tabA[e][0]+tabA[e][1]+tabS[e][0]) printf("  %3d | %lld | %lld | %lld\n",e,tabA[e][0],tabA[e][1],tabS[e][0]); }
