// Strongest-adversary test for Erdos 460(iii).
// R(n) = sum_{1<=a<n, no prime p<=a divides n-a} 1/a.
// Adversary: choose n mod p for primes p<=Y0 (coordinate descent on weighted
// survivor mass up to horizon L), CRT to r0 < Y0#, then search lifts
// n = r0 + k*Y0# (k<K) for the smallest exact mass up to Y2, then measure the
// chosen actual n band by band up to Y1.  Baselines: random lifts, primorial.
// usage: adv Y0 L K Y2 Y1 mode   (mode: 0 adversary, 1 primorial n=Y0#, 2 random residues)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>

typedef unsigned __int128 u128;
#define MAXL 64
typedef struct { int n; uint64_t d[MAXL]; } big; // little-endian limbs

static void big_set(big *x, uint64_t v){ x->n=1; x->d[0]=v; }
static uint64_t big_mod(const big *x, uint64_t p){ u128 r=0; for(int i=x->n-1;i>=0;i--){ r=((r<<64)|x->d[i])%p; } return (uint64_t)r; }
static void big_mul_small(big *x, uint64_t m){ u128 c=0; for(int i=0;i<x->n;i++){ u128 t=(u128)x->d[i]*m+c; x->d[i]=(uint64_t)t; c=t>>64; } if(c){ x->d[x->n++]=(uint64_t)c; } }
static void big_add_mul(big *x, const big *y, uint64_t m){ // x += y*m
  u128 c=0; int n = y->n> x->n ? y->n : x->n;
  for(int i=0;i<n || c;i++){ if(i>=x->n){ x->d[i]=0; x->n=i+1; } u128 t=(u128)x->d[i]+c; if(i<y->n) t+=(u128)y->d[i]*m; x->d[i]=(uint64_t)t; c=t>>64; } }
static uint64_t inv_mod(uint64_t a, uint64_t p){ int64_t t=0,nt=1,r=p,nr=a%p; while(nr){ int64_t q=r/nr, tmp; tmp=t-q*nt; t=nt; nt=tmp; tmp=r-q*nr; r=nr; nr=tmp;} if(t<0) t+=p; return t; }
static double big_log10(const big *x){ double v=0; for(int i=x->n-1;i>=0 && i>=x->n-2;i--) v=v*18446744073709551616.0+(double)x->d[i]; return log10(v)+64.0*log10(2.0)*(x->n>2?x->n-2:0); }

static uint32_t *primes; static int np;
static void sieve(uint64_t N){ char *c=calloc(N+1,1); np=0; primes=malloc(sizeof(uint32_t)*(N/ (N>100?(log(N)-1.1):1) +100)); for(uint64_t i=2;i<=N;i++){ if(!c[i]){ primes[np++]=i; for(uint64_t j=i*i;j<=N;j+=i) c[j]=1; } } free(c); }

static uint64_t rng=88172645463325252ULL; static uint64_t xr(){ rng^=rng<<13; rng^=rng>>7; rng^=rng<<17; return rng; }

// exact masses: alive bitmap over [1,Y], primes q<=Y with residues res(q)
static void band_mass(const big *n, uint64_t Y, double *bands, int nb, double *total){
  uint8_t *dead=calloc(Y+1,1);
  for(int i=0;i<np && primes[i]<=Y;i++){ uint64_t q=primes[i]; uint64_t r=big_mod(n,q); // a ≡ r mod q, a>=q
    uint64_t a = r; while(a<q) a+=q; for(;a<=Y;a+=q) dead[a]=1; }
  for(int b=0;b<nb;b++) bands[b]=0; *total=0;
  for(uint64_t a=1;a<=Y;a++) if(!dead[a]){ int b=63-__builtin_clzll(a); bands[b]+=1.0/a; *total+=1.0/a; }
  free(dead);
}

int main(int argc,char**argv){
  int Y0=atoi(argv[1]); uint64_t L=atoll(argv[2]); int K=atoi(argv[3]); uint64_t Y2=atoll(argv[4]); uint64_t Y1=atoll(argv[5]); int mode=atoi(argv[6]);
  if(argc>7) rng ^= atoll(argv[7])*0x9E3779B97F4A7C15ULL;
  uint64_t top = Y1> L? Y1:L; sieve(top);
  int k0=0; while(k0<np && primes[k0]<=Y0) k0++; // primes[0..k0) <= Y0
  uint32_t *res=calloc(k0,sizeof(uint32_t));
  if(mode==1){ for(int i=0;i<k0;i++) res[i]=0; }
  else if(mode==2){ for(int i=0;i<k0;i++) res[i]=xr()%primes[i]; }
  else {
    // coordinate descent on weighted survivors in [1,L] using primes<=Y0
    uint16_t *cnt=calloc(L+1,sizeof(uint16_t));
    double *acc=malloc(sizeof(double)*(Y0+1));
    for(int i=0;i<k0;i++) res[i]=UINT32_MAX;
    for(int sweep=0;sweep<4;sweep++){
      for(int i=0;i<k0;i++){ uint64_t p=primes[i];
        if(res[i]!=UINT32_MAX){ uint64_t a=res[i]; while(a<p)a+=p; for(;a<=L;a+=p) cnt[a]--; }
        for(uint64_t r=0;r<p;r++) acc[r]=0;
        for(uint64_t a=p;a<=L;a++) if(!cnt[a]) acc[a%p]+=1.0/a;
        uint64_t best=0; for(uint64_t r=1;r<p;r++) if(acc[r]>acc[best]) best=r;
        res[i]=best; { uint64_t a=best; while(a<p)a+=p; for(;a<=L;a+=p) cnt[a]++; }
      }
      double m=0; for(uint64_t a=1;a<=L;a++) if(!cnt[a]) m+=1.0/a;
      fprintf(stderr,"sweep %d: small-prime survivor mass up to L = %.6f\n",sweep,m);
    }
    free(cnt); free(acc);
  }
  // CRT
  big n, M; big_set(&n,0); big_set(&M,1);
  for(int i=0;i<k0;i++){ uint64_t p=primes[i]; uint64_t nm=big_mod(&n,p), mm=big_mod(&M,p);
    uint64_t t=((res[i]+p-nm)%p)*inv_mod(mm,p)%p; big_add_mul(&n,&M,t); big_mul_small(&M,p); }
  for(int i=0;i<k0;i++) if(big_mod(&n,primes[i])!=res[i]){fprintf(stderr,"CRT FAIL %u\n",primes[i]);return 1;}
  // lift search: n_k = n + k*M, k in [1,K]
  int nb=40; double bands[40], tot, best=1e9; int bestk=1;
  if(mode!=1){
    for(int k=1;k<=K;k++){ big t=n; big_add_mul(&t,&M,k); band_mass(&t,Y2,bands,nb,&tot); if(tot<best){best=tot;bestk=k;} }
  } else bestk=1;
  big t=n; big_add_mul(&t,&M, (mode==1)?0:bestk); if(mode==1){ t=M; }
  band_mass(&t,Y1,bands,nb,&tot);
  printf("Y0=%d mode=%d log10(n)=%.2f lift k=%d mass(<=Y2)=%.6f\n",Y0,mode,big_log10(&t),bestk,best);
  printf("total mass up to Y1=%llu: %.6f\n",(unsigned long long)Y1,tot);
  double cum=0; for(int b=0;b<nb;b++){ if((1ULL<<b)>Y1) break; cum+=bands[b]; printf("band 2^%d: %.5f  k*band=%.4f  cum=%.4f\n",b,bands[b],b?b*bands[b]:0,cum); }
  return 0;
}
