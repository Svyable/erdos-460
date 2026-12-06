/* Exact proper-only greedy weights for Erdos #460, both conventions.
   Independent reimplementation (ProofBot review). For each n<=N prints:
   n P_nozero P_zero U(n) Prop_greedy_proper_first
   where U(n)=sum over primes p<n of 1/dmin(p), dmin(p)=least d>=p with
   P^-(n-d)=p: an upper bound for the proper weight of ANY pairwise-coprime
   family (least-prime-factor injectivity). Uses spf sieve. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int *spf; static char *used; static int *mark;
static int nfac(int m,int*f){int k=0;while(m>1){int p=spf[m];f[k++]=p;while(m%p==0)m/=p;}return k;}
int main(int argc,char**argv){
  int N=atoi(argv[1]);
  spf=calloc(N+2,sizeof(int)); used=calloc(N+2,1); mark=calloc(N+2,sizeof(int));
  for(int i=2;i<=N;i++) if(!spf[i]) for(long j=i;j<=N;j+=i) if(!spf[j]) spf[j]=i;
  int f[32],g[32];
  for(int n=1;n<=N;n++){
    double P[2]={0,0};
    for(int b=0;b<2;b++){
      int touched[64]; (void)touched;
      /* used primes tracked via stamp array */
      int stamp=2*n+b+1; /* unique per (n,b) */
      if(b){int k=nfac(n,f);for(int i=0;i<k;i++)mark[f[i]]=stamp;}
      for(int d=1;d<n;d++){int m=n-d;int k=nfac(m,f);int ok=1;
        for(int i=0;i<k;i++) if(mark[f[i]]==stamp){ok=0;break;}
        if(!ok)continue;
        for(int i=0;i<k;i++)mark[f[i]]=stamp;
        if(m>=2 && spf[m]<=d) P[b]+=1.0/d;}
    }
    /* U(n) */
    double U=0; int stamp=-(n+1);
    for(int d=1;d<n;d++){int m=n-d; if(m<2)continue; int p=spf[m]; if(p<=d && mark[p]!=stamp){mark[p]=stamp;U+=1.0/d;}}
    /* proper-first greedy: scan d increasing, take proper translates compatible (no rough ones taken) */
    double G=0; stamp=-(N+n+2);
    for(int d=1;d<n;d++){int m=n-d; if(m<2||spf[m]>d)continue; int k=nfac(m,g);int ok=1;
      for(int i=0;i<k;i++) if(mark[g[i]]==stamp){ok=0;break;}
      if(!ok)continue; for(int i=0;i<k;i++)mark[g[i]]=stamp; G+=1.0/d;}
    printf("%d %.12f %.12f %.12f %.12f\n",n,P[0],P[1],U,G);
  }
  return 0;
}
