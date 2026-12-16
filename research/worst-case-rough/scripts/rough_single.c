/* Exact rough-sum computation for one n (Erdos 460, FC convention includeZero=true).
   Rough a: no prime p<=a divides n-a  (m=n-a=1 counts as rough).  By the
   selection lemma such a is always greedy-selected, so no greedy scan is needed.
   Segmented kill: prime p kills a>=p with a = n (mod p).
   usage: rough_single n [plateau_y]   (plateau_y: report weight for a<=y and a<=y+1)
   Output: summary line + per doubling band rows.
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef uint64_t u64;
static u64 *primes; static long np;
static void gen_primes(u64 lim){ /* primes<=lim, bit sieve */
  u64 nb=lim/2+1; unsigned char *c=calloc(nb/8+1,1); /* odd numbers: bit i <-> 2i+1 */
  primes=malloc(sizeof(u64)*(lim/2+10)); np=0; if(!c||!primes){fprintf(stderr,"alloc fail primes lim=%llu\n",(unsigned long long)lim); exit(3);}
  if(lim>=2) primes[np++]=2;
  for(u64 i=1;2*i+1<=lim;i++){
    if(!((c[i>>3]>>(i&7))&1)){ u64 p=2*i+1; primes[np++]=p;
      if(p*p<=lim) for(u64 j=(p*p-1)/2; 2*j+1<=lim; j+=p) c[j>>3]|=1<<(j&7); }
  }
  free(c);
}
#define NB 70
static char *psm; static u64 psm_lim;
static void small_prime_table(u64 lim){ psm_lim=lim; psm=calloc(lim+1,1); for(u64 i=2;i<=lim;i++) psm[i]=1; for(u64 i=2;i*i<=lim;i++) if(psm[i]) for(u64 j=i*i;j<=lim;j+=i) psm[j]=0; }
static int is_prime_small(u64 m){ return m<=psm_lim && psm[m]; }
int main(int argc,char**argv){
  if(argc<2){fprintf(stderr,"usage: rough_single n [y]\n");return 2;}
  u64 n=strtoull(argv[1],0,10); u64 y=argc>2?strtoull(argv[2],0,10):0;
  if(n<2){printf("n %llu rough 0\n",(unsigned long long)n);return 0;}
  u64 amax=n/2; /* a>n/2: m=n-a<a, rough only if m=1 */
  gen_primes(amax+1); small_prime_table((u64)sqrtl((long double)n)+3);
  u64 sq=(u64)sqrtl((long double)n);
  double band[NB]={0}, bandp[NB]={0}, bandc[NB]={0}; long bandn[NB]={0};
  double total=0, primepart=0, comppart=0, le_sqrt=0, gt_sqrt=0, plateau_y=0, plateau_y1=0;
  long cnt=0;
  const u64 S=1u<<20;
  char *dead=malloc(S), *comp=malloc(S);
  u64 *rem=malloc(sizeof(u64)*S);
  for(u64 L=1; L<=amax; L+=S){
    u64 R=L+S-1; if(R>amax) R=amax; u64 len=R-L+1;
    memset(dead,0,len);
    /* primes p<=R */
    long lo=0, hi=np; while(lo<hi){long md=(lo+hi)/2; if(primes[md]<=R) lo=md+1; else hi=md;}
    long pmax=lo; /* primes[0..pmax) <= R */
    #pragma omp parallel for schedule(dynamic,64)
    for(long i=0;i<pmax;i++){
      u64 p=primes[i];
      u64 r=n%p; /* a = n mod p */
      u64 st=L>p?L:p;
      u64 a=st + (r + p - st%p)%p;
      for(; a<=R; a+=p) dead[a-L]=1;
    }
    /* compositeness of m=n-a: remove primes <= sqrt(n) */
    for(u64 k=0;k<len;k++){ rem[k]=n-(L+k); comp[k]=0; }
    u64 slim=(u64)sqrtl((long double)n)+1;
    for(long i=0;i<np && primes[i]<=slim;i++){
      u64 p=primes[i]; u64 r=n%p;
      u64 a=L + (r + p - L%p)%p;
      for(; a<=R; a+=p){ u64 k=a-L; comp[k]=1; while(rem[k]%p==0) rem[k]/=p; }
    }
    for(u64 k=0;k<len;k++){
      u64 a=L+k; if(dead[k]) continue;
      u64 m=n-a; int isprime;
      if(m<2) isprime=0;
      else if(!comp[k]) isprime=1;          /* no prime <= sqrt(n) divides m */
      else isprime = (rem[k]==1 && m<=slim && is_prime_small(m));
      double w=1.0/(double)a;
      total+=w; cnt++;
      int j=63-__builtin_clzll(a); if(a==1) j=0;
      band[j]+=w; bandn[j]++;
      if(isprime){primepart+=w; bandp[j]+=w;} else {comppart+=w; bandc[j]+=w;}
      if(a<=sq) le_sqrt+=w; else gt_sqrt+=w;
      if(y && a<=y) plateau_y+=w;
      if(y && a<=y+1) plateau_y1+=w;
    }
  }
  /* a=n-1 */
  { double w=1.0/(double)(n-1); total+=w; cnt++; int j=63-__builtin_clzll(n-1); band[j]+=w; bandc[j]+=w; bandn[j]++; comppart+=w; if(n-1<=sq) le_sqrt+=w; else gt_sqrt+=w;}
  printf("SUMMARY n=%llu rough=%.9f terms=%ld prime_m=%.9f composite_or_unit_m=%.9f a_le_sqrt=%.9f a_gt_sqrt=%.9f lln=%.6f",
    (unsigned long long)n,total,cnt,primepart,comppart,le_sqrt,gt_sqrt,log(log((double)n)));
  if(y) printf(" rough_a_le_y=%.9f rough_a_le_y1=%.9f after_y=%.9f", plateau_y, plateau_y1, total-plateau_y);
  printf("\n");
  for(int j=0;j<NB;j++) if(bandn[j]) printf("BAND n=%llu j=%d lo=%llu hi=%llu w=%.9f w_prime_m=%.9f w_comp_m=%.9f cnt=%ld\n",
    (unsigned long long)n,j,j?(1ULL<<j)+1:1ULL, 2ULL<<j >n-1? n-1: (2ULL<<j), band[j],bandp[j],bandc[j],bandn[j]);
  return 0;
}
