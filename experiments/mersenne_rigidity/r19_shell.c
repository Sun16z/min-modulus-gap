/* r19_shell.c: round-18 checks on every one-AP (DU) prefix, y = 1.
   p2 = 0: Lemma DS (|A n (A+t)| = 2 for t = +-1, <= 1 otherwise; A = P_1), Lemma SE with T = H_{r+1} and with T = first s points,
   bound M2 (m_2 <= c(T) - u(T) - 1 when m_1 <= 0), Lemma DT (w - 2 in P_2 iff w = 4, w - 3 in W or w = 2v + 2), Theorem SDR.
   All prefixes with m_1 <= 0: shell structure (|H_{r+1}|, C = |H_r| - |P_2|, E+, E-, holes, H_{r+1} minus (z - P_1)), and the
   SC-Shell pattern H_{r+1} = (z - P_1) u {z +- 2} with C <= 2.   Usage: ./r19_shell M < PRE-lines */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define UNSEEN 1000000
static int M,D[1<<14],q[1<<14]; static char inA[1<<14],inT[1<<14],mk[1<<14];
int main(int c,char**v){ M=atoi(v[1]); static char L[4096];
  long tot=0,n0=0,dsbad=0,sebad=0,sebad2=0,m2bad=0,m2n=0,dtbad=0,sdrn=0,sdrbad=0,m1neg=0,scs=0,scs0=0;
  while(fgets(L,sizeof L,stdin)){ if(strncmp(L,"PRE",3)) continue; int W[64],r=0; char*p=L+3,*e;
    for(;;){long x=strtol(p,&e,10); if(e==p)break; W[r++]=(int)x; p=e;}
    int pp=0; for(int i=0;i<r;i++) for(int j=0;j<r;j++) if((W[i]+2)%M==W[j]) pp++;
    int G[66],g=0; G[g++]=1; G[g++]=M-1; for(int i=0;i<r;i++) G[g++]=W[i]; int s=r+3;
    int A[70]; A[0]=0; A[1]=1; A[2]=M-1; for(int i=0;i<r;i++) A[3+i]=W[i];
    for(int i=0;i<M;i++) D[i]=UNSEEN; D[0]=0; int h=0,t=0; q[t++]=0;
    while(h<t){int u=q[h++]; for(int j=0;j<g;j++){int w=(u+G[j])%M; if(D[w]==UNSEEN){D[w]=D[u]+1;q[t++]=w;}}}
    int P2=0,Hr=0,H1=0; for(int z=0;z<M;z++){ if(D[z]<=2)P2++; if(D[z]>=r+1)Hr++; if(D[z]>=r+2)H1++; }
    int m1=s-H1, m2=P2-Hr, C=Hr-P2;
    int Ep=0,Em=0; for(int i=0;i<r;i++) for(int j=0;j<r;j++){ if(i==j) continue; if((2*W[i]+2)%M==W[j]) Ep++; if(((2*W[i]-2)%M+M)%M==W[j]) Em++; }
    memset(inA,0,M); for(int i=0;i<s;i++) inA[A[i]]=1;
    int Tl[16384],nt=0; for(int z=0;z<M;z++) if(D[z]>=r+2) Tl[nt++]=z;
    if(!pp){ n0++;
      /* DS */
      static int cnt[1<<14]; memset(cnt,0,sizeof(int)*M);
      for(int i=0;i<s;i++) for(int j=0;j<s;j++) if(i!=j) cnt[((A[i]-A[j])%M+M)%M]++;
      for(int d=1;d<M;d++){ int lim=(d==1||d==M-1)?2:1; if(cnt[d]>lim) dsbad++; if((d==1||d==M-1) && cnt[d]!=2) dsbad++; }
      /* SE on T (full shell, and first s points) */
      for(int pass=0;pass<2;pass++){ int k=pass? (nt<s?nt:s) : nt; if(k==0) continue;
        memset(inT,0,M); for(int i=0;i<k;i++) inT[Tl[i]]=1;
        memset(mk,0,M); int U=0; for(int i=0;i<k;i++) for(int a=0;a<s;a++){ int z=((Tl[i]-A[a])%M+M)%M; if(!mk[z]){mk[z]=1;U++;} }
        long uu=0; for(int i=0;i<k;i++) for(int j=i+1;j<k;j++){ if(!cnt[((Tl[j]-Tl[i])%M+M)%M]) uu++; }
        /* runs of length >= 2 on the cycle */
        int cc=0; int all=1; for(int i=0;i<k;i++){ int z=Tl[i]; if(!inT[(z+M-1)%M] && inT[(z+1)%M]) cc++; } for(int i=0;i<k;i++) if(!inT[(Tl[i]+M-1)%M]) all=0; if(all && k>0) cc=1;
        long rhs=(long)s*k-(long)k*(k-1)/2+uu-cc; if(U<rhs){ if(pass) sebad2++; else sebad++; }
        if(pass && m1<=0 && k==s){ m2n++; if(m2>cc-uu-1) m2bad++; } }
      /* DT */
      for(int i=0;i<r;i++){ int w=W[i]; int in=D[((w-2)%M+M)%M]<=2; int pred=(w==4); for(int j=0;j<r;j++){ if((W[j]+3)%M==w) pred=1; if((2*W[j]+2)%M==w) pred=1; } if(in!=pred) dtbad++; }
      /* SDR */
      for(int i=0;i<M;i++) if(D[i]>=r+3 || (D[i]==UNSEEN)) { int z=i; if(D[(z+2)%M]>=r+2){ sdrn++; if(Ep<r-C-2) sdrbad++; } if(D[(z+M-2)%M]>=r+2){ sdrn++; if(Em<r-C-2) sdrbad++; } }
    }
    if(m1<=0){ m1neg++; int holes=0; int best=1<<30, bz=-1; for(int z=0;z<M;z++) if(D[z]>=r+3){ holes++;
        memset(mk,0,M); for(int a=0;a<s;a++) mk[((z-A[a])%M+M)%M]=1; int ex=0,exin=0; for(int i=0;i<nt;i++) if(!mk[Tl[i]]) ex++; 
        if(ex<best){best=ex;bz=z;} }
      int pat=0; if(bz>=0 && best==1 && C<=2){ int z=bz; memset(mk,0,M); for(int a=0;a<s;a++) mk[((z-A[a])%M+M)%M]=1; int all=1; for(int a=0;a<s;a++) if(D[((z-A[a])%M+M)%M]<r+2) all=0;
        for(int i=0;i<nt;i++) if(!mk[Tl[i]]){ int d=((Tl[i]-z)%M+M)%M; if(d==2||d==M-2) pat=all; } }
      if(pat){ scs++; if(!pp) scs0++; }
      if(!pp || getenv("ALL")) printf("  m1<=0 p2=%d |H_{r+1}|=%d C=%d E+=%d E-=%d holes=%d min|H_{r+1} minus (z-P1)|=%d SCshell=%d W=%s",pp,H1,C,Ep,Em,holes,bz>=0?best:-1,pat,L+3);
    }
    tot++; }
  printf("M=%d prefixes=%ld p2=0: %ld | DS violations %ld | SE violations (T=H_{r+1}) %ld (T=first s) %ld | M2 tested %ld violations %ld | DT violations %ld | SDR tests %ld violations %ld\n",M,tot,n0,dsbad,sebad,sebad2,m2n,m2bad,dtbad,sdrn,sdrbad);
  printf(" m1<=0: %ld prefixes; SC-Shell pattern holds for %ld (p2=0: %ld)\n",m1neg,scs,scs0); return 0; }
