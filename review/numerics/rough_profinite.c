/* Monte Carlo of the profinite truncations V_D (ProperLimitingLaw.md sec. 3).
   X Haar-uniform: independent uniform residues r_p = X mod p for primes p<=D.
   Offset d: primes(X-d) restricted to p<=D are those with d = r_p (mod p).
   Greedy through D (both conventions) only involves primes < D.
   usage: profinite D samples seed cond c y
     cond=1: condition on X = -c (mod every prime <= y)  (zero-liminf cylinder)
   Output per sample: V_D for convention b=0 (no zero) and b=1 (zero) at checkpoints. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static uint64_t s; static uint64_t rnd(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
int main(int argc,char**argv){
  int D=atoi(argv[1]),S=atoi(argv[2]); s=strtoull(argv[3],0,10)*2654435761u+88172645463325252ull;
  int cond=argc>4?atoi(argv[4]):0, c=argc>5?atoi(argv[5]):0, y=argc>6?atoi(argv[6]):0;
  char*comp=calloc(D+1,1); int*pr=malloc(sizeof(int)*(D+1)); int np=0;
  for(int i=2;i<=D;i++){if(!comp[i]){pr[np++]=i;for(long j=(long)i*i;j<=D;j+=i)comp[j]=1;}}
  int*r=malloc(sizeof(int)*np);
  /* adjacency: for each d, list of prime indices: build via counting */
  int*cnt=malloc(sizeof(int)*(D+2)); int*start=malloc(sizeof(int)*(D+2));
  long tot=0; for(int i=0;i<np;i++) tot+=D/pr[i]+1;
  int*lst=malloc(sizeof(int)*tot); int*minp=malloc(sizeof(int)*(D+1));
  int*usedstamp=calloc(np,sizeof(int)); int stamp=0;
  int ck[]={10,100,1000,10000,100000,1000000};
  for(int t=0;t<S;t++){
    for(int i=0;i<np;i++){ if(cond && pr[i]<=y) r[i]=((-c)%pr[i]+pr[i])%pr[i]; else r[i]=rnd()%pr[i]; }
    for(int d=0;d<=D+1;d++)cnt[d]=0;
    for(int i=0;i<np;i++){int d0=r[i]?r[i]:pr[i]; for(int d=d0;d<=D;d+=pr[i])cnt[d]++;}
    start[1]=0; for(int d=1;d<=D;d++)start[d+1]=start[d]+cnt[d];
    for(int d=1;d<=D;d++){cnt[d]=0;minp[d]=0;}
    for(int i=0;i<np;i++){int d0=r[i]?r[i]:pr[i]; for(int d=d0;d<=D;d+=pr[i]){lst[start[d]+cnt[d]++]=i; if(!minp[d])minp[d]=pr[i];}}
    printf("%d",t); { double R=0; int k=0; for(int d=1;d<=D;d++){ if(!minp[d] || minp[d]>d) R+=1.0/d; if(d==ck[k]){printf(" %.9f",R);k++;} } }
    for(int b=0;b<0;b++){
      stamp++; double V=0; int k=0;
      if(b) for(int i=0;i<np;i++) if(r[i]==0) usedstamp[i]=stamp;
      for(int d=1;d<=D;d++){
        int ok=1; for(int j=start[d];j<start[d+1];j++) if(usedstamp[lst[j]]==stamp){ok=0;break;}
        if(ok){ for(int j=start[d];j<start[d+1];j++) usedstamp[lst[j]]=stamp;
                if(minp[d] && minp[d]<=d) V+=1.0/d; }
        if(d==ck[k]){printf(" %.9f",V);k++;}
      }
      if(D!=ck[k-1]) printf(" %.9f",V);
    }
    printf("\n");
  }
  return 0;
}
