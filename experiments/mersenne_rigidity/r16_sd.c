/* r16_sd.c: checks ChatGPT round-15 Lemma SD (Sitjar's Lemma 3.5 moved to (DU)) on every one-AP (DU) prefix, y = 1.
   For s(S)+2w = s(Q) (w in W, S in W\{w}): checks w notin Q, S not subset of Q, |Q| <= |S|, and
   SD1: |K_Q| <= max(0, r-|Q|-1).  SD2: |P_j| >= sum_{i<=j} C(r,i) + ceil(sum_{i<=j-2} C(r,i) / r), 2 <= j <= r+1.
   Also reports the slack of SD2 at the middle j.  Usage: ./sd M < PRE-lines */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define UNSEEN 1000000
static int C(int a,int b){ if(b<0||b>a) return 0; long c=1; for(int i=0;i<b;i++) c=c*(a-i)/(i+1); return (int)c; }
int main(int c,char**v){ int M=atoi(v[1]); static char L[4096]; static int D[1<<14],q[1<<14],where[1<<14];
  long bad5=0,n5=0; long tot=0,bad1=0,bad2=0,bad3=0,bad4=0,badSD1=0,badSD2=0,eq1=0,hits=0; double slack=0; int jm=0;
  while(fgets(L,sizeof L,stdin)){ if(strncmp(L,"PRE",3)) continue; int W[64],r=0; char*p=L+3,*e;
    for(;;){long x=strtol(p,&e,10); if(e==p)break; W[r++]=(int)x; p=e;}
    int nb=1<<r; static int bs[1<<12]; for(int i=0;i<M;i++) where[i]=-1;
    for(int U=0;U<nb;U++){ long s=0; for(int i=0;i<r;i++) if(U>>i&1) s+=W[i]; bs[U]=(int)(s%M); where[bs[U]]=U; }
    static int K[1<<12]; static int SW[1<<12][16]; memset(K,0,sizeof(int)*nb);
    for(int i=0;i<r;i++) for(int S=0;S<nb;S++){ if(S>>i&1) continue; int z=(bs[S]+2*W[i])%M; int Q=where[z]; if(Q<0) continue; hits++;
      if(Q>>i&1) bad1++; if((S&~Q)==0) bad2++; if(__builtin_popcount(Q)>__builtin_popcount(S)) bad3++;
      if(K[Q]>>i&1) bad4++; K[Q]|=1<<i; SW[Q][i]=S; }
    /* step 3 of the proof: v in S_w and v in K_Q  =>  |S_w| >= |S_v| + 2 (round-16 red team) */
    for(int Q=0;Q<nb;Q++) for(int i=0;i<r;i++) if(K[Q]>>i&1) for(int j=0;j<r;j++) if(j!=i && (K[Q]>>j&1) && (SW[Q][i]>>j&1))
      { if(__builtin_popcount(SW[Q][i]) < __builtin_popcount(SW[Q][j])+2) bad5++; n5++; }
    for(int Q=0;Q<nb;Q++){ int k=__builtin_popcount(K[Q]), lim=r-__builtin_popcount(Q)-1; if(lim<0) lim=0; if(k>lim) badSD1++; if(k==lim && k>0) eq1++; }
    int G[66],g=0; G[g++]=1; G[g++]=M-1; for(int i=0;i<r;i++) G[g++]=W[i];
    for(int i=0;i<M;i++) D[i]=UNSEEN; D[0]=0; int h=0,t=0; q[t++]=0;
    while(h<t){int u=q[h++]; for(int j=0;j<g;j++){int w=(u+G[j])%M; if(D[w]==UNSEEN){D[w]=D[u]+1;q[t++]=w;}}}
    int P[70]={0}; for(int z=0;z<M;z++) P[D[z]<69?D[z]:69]++; for(int j=1;j<70;j++) P[j]+=P[j-1];
    for(int j=2;j<=r+1;j++){ int a=0,b=0; for(int i=0;i<=j;i++) a+=C(r,i); for(int i=0;i<=j-2;i++) b+=C(r,i); int lb=a+(b+r-1)/r; if(P[j]<lb) badSD2++; }
    jm=(r+2)/2; { int a=0,b=0; for(int i=0;i<=jm;i++) a+=C(r,i); for(int i=0;i<=jm-2;i++) b+=C(r,i); slack+=(double)P[jm]/(a+(b+r-1)/r); }
    tot++; }
  printf("M=%d prefixes=%ld double-reps landing in B=%ld | violations: w in Q %ld, S in Q %ld, |Q|>|S| %ld, dup %ld, SD1 %ld (equality cases %ld), SD2 %ld, step-3 pairs %ld violations %ld | mean |P_j|/SD2 at j=%d: %.2f\n",
    M,tot,hits,bad1,bad2,bad3,bad4,badSD1,eq1,badSD2,n5,bad5,jm,slack/tot);
  return 0; }
