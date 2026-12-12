#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>

// Greedy anchored scan: a=1..Amax-1, select if gcd(a,n)=1 and not blocked.
// Blocked[a] set when earlier selected b with prime p|n-b, p<Amax, a=b mod p.
// Prime factors p<Amax of n-a obtained by segmented sieve (CSR incidence).
// n fits in 64-bit. Amax <= 20M in our runs.

static int *primes; static int nprimes;
static void sieve_primes(int N){
  char *comp=calloc(N+1,1); primes=malloc((N/10+100)*sizeof(int)); nprimes=0;
  for(int i=2;i<=N;i++) if(!comp[i]){ primes[nprimes++]=i; if((long long)i*i<=N) for(long long j=1LL*i;j<=N;j+=i) comp[j]=1; }
  free(comp);
}

typedef struct { double Wsel, Wforced; long long nsel, nforced; } Res;

// scan a<Amax (Amax exclusive bound), Y = primorial cutoff (0 if general n, candidate via gcd)
static Res scan_primorial(long long n, int Y, int Amax, int shells){
  // candidate[a]=1 iff gcd(a,n)=1 ; for primorial mark multiples of p<=Y
  unsigned char *cand=malloc(Amax); memset(cand,1,Amax);
  if(Y>0){ for(int i=0;i<nprimes && primes[i]<=Y;i++){ int p=primes[i]; for(int a=p;a<Amax;a+=p) cand[a]=0; } }
  else { for(int a=2;a<Amax;a++){ long long x=a,y=n; while(y){ long long t=x%y;x=y;y=t; } if(x>1) cand[a]=0; } }
  cand[1]=1;
  // CSR incidence of primes p<Amax, p>Y (p<=Y cannot divide n-a for candidate a), p|n-a
  uint32_t *cnt=calloc(Amax+1,sizeof(uint32_t));
  for(int i=0;i<nprimes;i++){ int p=primes[i]; if(p<=Y) continue; if(p>=Amax) break;
    int r=(int)(n%p); int a0 = r? r : p; if(a0==0) a0=p;
    for(int a=a0;a<Amax;a+=p) cnt[a]++; }
  uint32_t *off=malloc((Amax+1)*sizeof(uint32_t)); uint64_t tot=0;
  for(int a=0;a<Amax;a++){ off[a]=(uint32_t)tot; tot+=cnt[a]; }
  off[Amax]=(uint32_t)tot;
  fprintf(stderr,"n=%lld Amax=%d incidences=%llu\n",n,Amax,(unsigned long long)tot);
  int32_t *inc=malloc((tot?tot:1)*sizeof(int32_t));
  uint32_t *cur=malloc(Amax*sizeof(uint32_t)); memcpy(cur,off,Amax*sizeof(uint32_t));
  for(int i=0;i<nprimes;i++){ int p=primes[i]; if(p<=Y) continue; if(p>=Amax) break;
    int r=(int)(n%p); int a0 = r? r : p;
    for(int a=a0;a<Amax;a+=p) inc[cur[a]++]=p; }
  free(cur); free(cnt);
  unsigned char *blocked=calloc(Amax,1);
  Res R={0,0,0,0};
  double shellW[64]={0}, shellF[64]={0}; long long shellC[64]={0};
  for(int a=1;a<Amax;a++){
    if(!cand[a]) continue;
    // forced rough: no prime factor p<=a of n-a (incidence p<Amax; a<Amax)
    int forced=1;
    for(uint32_t k=off[a];k<off[a+1];k++){ if(inc[k]<=a){ forced=0; break; } }
    if(forced){ R.Wforced+=1.0/a; R.nforced++; }
    if(blocked[a]) continue;
    R.Wsel+=1.0/a; R.nsel++;
    int j=0; while((1<<(j+1))<=a && j<62) j++;
    shellW[j]+=1.0/a; shellC[j]++; if(forced) shellF[j]+=1.0/a;
    for(uint32_t k=off[a];k<off[a+1];k++){ int p=inc[k];
      for(long long a2=(long long)a+p;a2<Amax;a2+=p) blocked[a2]=1; }
  }
  if(shells){ for(int j=0;j<40;j++) if(shellC[j]) printf("  shell (%d,%d] selW=%.6f forcedW=%.6f count=%lld\n",1<<j,1<<(j+1),shellW[j],shellF[j],shellC[j]); }
  free(cand); free(off); free(inc); free(blocked);
  return R;
}

int main(){
  sieve_primes(20000000);
  int Ys[]={2,3,5,7,11,13,17,19,23,29,31,37,41};
  long long n=1; int idx=0;
  // primorials: multiply primes in order; Y = that prime
  long long prim=1;
  for(int i=0;i<nprimes;i++){ int p=primes[i]; if(p>41) break; prim*=p;
    int Amax=(int)floor(sqrt((double)prim))+1; while((long long)Amax*Amax<=prim) Amax++;
    // a < sqrt(n): a <= Amax-1 with (Amax-1)^2 < n approx; use Amax=floor(sqrt(n-1))+1
    Amax=(int)floor(sqrt((double)(prim-1)))+1;
    Res R=scan_primorial(prim,p,Amax, p>=29);
    printf("PRIM Y=%d n=%lld sqrt=%.1f Wmid(Y<a<sqrt)=%.6f Wforced_mid=%.6f nsel_mid=%lld nforced_mid=%lld logY=%.4f\n",
      p,prim,sqrt((double)prim), R.Wsel-1.0- (0), R.Wforced-1.0, R.nsel-1, R.nforced-1, log((double)p));
    // note Wsel includes a=1 (weight1); middle excludes a<=Y, but no selected 2..Y, so subtract 1
    if(p<=19){ Res F=scan_primorial(prim,p,(int)prim,0);
      printf("FULL Y=%d n=%lld W=%.6f Wforced=%.6f nsel=%lld\n",p,prim,F.Wsel,F.Wforced,F.nsel); }
  }
  // minima of full W over n blocks, n<=10000, general scan Amax=n
  int bounds[]={100,300,1000,3000,10000,20000};
  int lo=2;
  for(int bi=0;bi<6;bi++){ double best=1e9; int bestn=0;
    for(int nn=lo;nn<=bounds[bi];nn++){ Res R=scan_primorial(nn,0,nn,0);
      if(R.Wsel<best){ best=R.Wsel; bestn=nn; } }
    printf("MINBLOCK %d..%d: minW=%.6f at n=%d\n",lo,bounds[bi],best,bestn); lo=bounds[bi]+1; }
  // multiples of 210 / 2310: middle weight a<sqrt(n), search min over k
  for(int base_i=0;base_i<2;base_i++){
    long long base = base_i?2310:210; int K = base_i?2000:20000;
    double b=1e9; long long bk=0,bn=0; double sum=0;
    for(int k=1;k<=K;k++){ long long nn=base*k; int Amax=(int)floor(sqrt((double)(nn-1)))+1;
      Res R=scan_primorial(nn,0,Amax,0); double w=R.Wsel; sum+=w;
      if(k>10 && w<b){ b=w; bk=k; bn=nn; } }
    printf("MULT base=%lld K=%d min W(a<sqrt n)=%.6f at k=%lld n=%lld mean=%.6f\n",base,K,b,bk,bn,sum/K);
  }
  // larger primorial multiples
  long long bases[]={30030,510510}; int Ks[]={500,100};
  for(int bi2=0;bi2<2;bi2++){ long long base=bases[bi2]; int K=Ks[bi2];
    double b=1e9; long long bk=0,bn=0; double sum=0;
    for(int k=1;k<=K;k++){ long long nn=base*k; int Amax=(int)floor(sqrt((double)(nn-1)))+1;
      Res R=scan_primorial(nn,0,Amax,0); sum+=R.Wsel;
      if(k>1 && R.Wsel<b){ b=R.Wsel; bk=k; bn=nn; } }
    printf("MULT base=%lld K=%d min(k>1) W(a<sqrt n)=%.6f at k=%lld n=%lld mean=%.6f\n",base,K,b,bk,bn,sum/K); }
  // random multiples of 210 near 29# scale: CRT residues mod p>7 effectively random
  unsigned long long rng=88172645463325252ULL;
  double b=1e9,sum=0; long long bn=0;
  for(int t=0;t<200;t++){ rng^=rng<<13; rng^=rng>>7; rng^=rng<<17;
    long long nn=6000000000LL + (long long)(rng%500000000ULL); nn-=nn%210;
    int Amax=(int)floor(sqrt((double)(nn-1)))+1;
    Res R=scan_primorial(nn,0,Amax,0); sum+=R.Wsel;
    if(R.Wsel<b){ b=R.Wsel; bn=nn; } }
  printf("RAND210 n~6e9 trials=200 min W(a<sqrt n)=%.6f at n=%lld mean=%.6f (primorial29 Wmid+1=1.965678)\n",b,bn,sum/200);
  return 0;
}
