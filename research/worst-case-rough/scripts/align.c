/* Alignment test (computed evidence only). For n given as decimal string, cutoff A:
   For each a<=A classify by least killer prime.
   Per doubling band (lo=2^j): among a that survive all primes p<=log n (small-prime survivors),
   count/weight killed by primes in (log n, sqrt(lo)], (sqrt(lo), lo], (lo, 2*lo].
   Also count survivors. Compare kill fraction with random expectation ~ 1 - prod (1-1/p) over those ranges.
   Also: for primes q in (lo, 2lo], do they hit small-prime survivors more than their share?
   usage: align A n label
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
static int *primes, np;
static void gen(int lim){ char*c=calloc(lim+1,1); primes=malloc(sizeof(int)*(lim+2)); np=0;
  for(int i=2;i<=lim;i++) if(!c[i]){ primes[np++]=i; for(long j=(long)i*i;j<=lim;j+=i) c[j]=1;} free(c);}
static uint64_t modstr(const char*s, uint64_t p){ uint64_t r=0; for(;*s;s++){ if(*s<'0'||*s>'9') continue; r=(r*10+(uint64_t)(*s-'0'))%p;} return r; }
static double logn_decimal(const char*s){ while(*s=='0') s++; int len=strlen(s); int k=len<18?len:18; char b[20]; strncpy(b,s,k); b[k]=0; return log(atof(b)) + (len-k)*log(10.0); }
#define NB 64
int main(int argc,char**argv){
  long A=atol(argv[1]); const char*ns=argv[2]; const char*lab=argv[3];
  double logn=logn_decimal(ns);
  gen((int)A+1);
  int *kill=calloc(A+2,sizeof(int)); char *small=malloc(A+2); memset(small,1,A+2);
  for(int i=0;i<np;i++){ long p=primes[i]; long r=(long)modstr(ns,(uint64_t)p); long a=(r==0)?p:r; if(a<p)a+=p;
    for(;a<=A;a+=p){ if(!kill[a]) kill[a]=(int)p; if((double)p<=logn) small[a]=0; } }
  printf("label j lo hi smallsurv_cnt smallsurv_w killed_by_mid_cnt killed_by_mid_w killed_by_sqrtA_A_cnt killed_by_A_2A_cnt killed_by_A_2A_w final_surv_cnt final_surv_w expect_survive_frac_after_small\n");
  for(int j=1;j<NB;j++){
    long lo=1L<<j, hi=2L<<j; if(lo>A) break; if(hi>A) hi=A;
    if((double)lo<=logn) continue;
    long sc=0, mc=0, qc=0, bc=0, fc=0; double sw=0, mw=0, bw=0, fw=0;
    for(long a=lo+ (j?1:0); a<=hi; a++){
      if(!small[a]) continue;
      sc++; sw+=1.0/a;
      int k=kill[a];
      if(k){
        double sq=sqrt((double)lo);
        if(k<=sq){ mc++; mw+=1.0/a; }
        else if(k<=lo){ qc++; }
        else { bc++; bw+=1.0/a; }
      } else { fc++; fw+=1.0/a; }
    }
    /* expected fraction of small survivors that survive primes in (log n, hi] : prod_{logn<p<=hi}(1-1/p) ~ log(logn)/log(hi) */
    double ef = log(logn)/log((double)hi);
    printf("%s %d %ld %ld %ld %.6f %ld %.6f %ld %ld %.6f %ld %.6f %.4f\n",lab,j,lo,hi,sc,sw,mc,mw,qc,bc,bw,fc,fw,ef);
  }
  return 0;
}
