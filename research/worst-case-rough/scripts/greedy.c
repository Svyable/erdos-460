/* Exact greedy scan, FC convention includeZero=true, via offset form:
   scan offsets m = n-a descending from n-1 down to 1; offset m is selected iff
   gcd(m,n)=1 and gcd(m,t)=1 for all previously selected offsets t.
   Equivalent prime form: m selected iff none of its prime factors is used;
   used starts as primes of n (offset 0) -- except offset n-1 (=a=1) is always
   selected by the rule t=1, and always is since gcd(n-1,n)=1.
   Also checks: every rough a is selected.
   usage: greedy n [n2 ...]   prints n total rough proper nsel nrough
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef uint64_t u64;
static uint32_t *spf; static u64 spfN;
static void build_spf(u64 N){ spfN=N; spf=calloc(N+1,sizeof(uint32_t));
  for(u64 i=2;i<=N;i++) if(!spf[i]){ for(u64 j=i;j<=N;j+=i) if(!spf[j]) spf[j]=(uint32_t)i; } }
static uint32_t *stamp; static uint32_t cur=0;
static int nfac(u64 m, uint32_t *f){int k=0; if(m<=spfN){ while(m>1){uint32_t p=spf[m]; f[k++]=p; while(m%p==0)m/=p;} return k;}
  for(u64 d=2; d*d<=m; d++) if(m%d==0){ f[k++]=d; while(m%d==0) m/=d; } if(m>1) f[k++]=(uint32_t)m; return k; }
int main(int argc,char**argv){
  u64 mx=0; for(int i=1;i<argc;i++){ u64 n=strtoull(argv[i],0,10); if(n>mx) mx=n; }
  if(mx>4000000000ULL){ fprintf(stderr,"n too large for spf table\n"); return 2; }
  build_spf(mx+1);
  u64 plim=mx+1; stamp=calloc(plim+1,sizeof(uint32_t));
  uint32_t f[20];
  for(int i=1;i<argc;i++){
    u64 n=strtoull(argv[i],0,10);
    if(n<2){ printf("%llu 0 0 0 0 0\n",(unsigned long long)n); continue;}
    cur++; if(cur==0){cur=1;}
    int k=nfac(n,f); for(int j=0;j<k;j++) stamp[f[j]]=cur;
    double tot=0, rough=0; long nsel=0, nrough=0, viol=0;
    for(u64 a=1;a<n;a++){
      u64 m=n-a; k=nfac(m,f); int ok=1;
      for(int j=0;j<k;j++) if(stamp[f[j]]==cur){ok=0;break;}
      if(a==1) ok=1;
      /* rough? */ int isr = (m==1) || (spf[m]>a);
      if(!ok){ if(isr) viol++; continue; }
      for(int j=0;j<k;j++) stamp[f[j]]=cur;
      tot+=1.0/(double)a; nsel++;
      if(isr){ rough+=1.0/(double)a; nrough++; }
    }
    printf("n=%llu total=%.9f rough=%.9f proper=%.9f nsel=%ld nrough=%ld rough_not_selected=%ld lln=%.6f\n",
      (unsigned long long)n,tot,rough,tot-rough,nsel,nrough,viol,log(log((double)n)));
  }
  return 0;
}
