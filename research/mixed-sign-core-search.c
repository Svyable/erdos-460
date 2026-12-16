#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>
// Exact-formula search: for each odd prime p<=N, E_C(p), core(p)=parityC+E_C,
// max_{4<=D<=p} core(D), max_{D<=p} E_C(D).  corr via q-sieve.
static int N; static char *comp; static int *primes; static int np;
static double *a,*H,*w;
int main(int argc,char**argv){
 N=atoi(argv[1]);
 comp=calloc(N+1,1); primes=malloc((N+1)*sizeof(int));
 for(int i=2;i<=N;i++) if(!comp[i]){primes[np++]=i; if((long long)i*i<=N) for(long long j=1LL*i*i;j<=N;j+=i) comp[j]=1;}
 a=malloc((N+1)*sizeof(double)); H=malloc((N+1)*sizeof(double)); w=malloc((N+1)*sizeof(double));
 double ca=1,ch=1; int pi=0;
 for(int d=0;d<=N;d++){ while(pi<np&&primes[pi]<=d){int q=primes[pi++]; ca*=1-1.0/q; if(q>2)ch*=1-1.0/((double)(q-1)*(q-1));} a[d]=ca;H[d]=ch;w[d]=d?ca/d:0; }
 double bestEC=-1e9,bestCore=-1e9,bestCoreD=-1e9,bestECD=-1e9;
 int argEC=0,argCore=0,argCoreP=0,argCoreD=0,argECP=0,argECD=0;
 double t0=omp_get_wtime();
 #pragma omp parallel
 {
  double *corr=malloc(N*sizeof(double));
  double lEC=-1e9,lCore=-1e9,lCoreD=-1e9,lECD=-1e9; int laEC=0,laCore=0,laCoreP=0,laCoreD=0,laECP=0,laECD=0;
  #pragma omp for schedule(dynamic,64)
  for(int idx=1;idx<np;idx++){
   int p=primes[idx];
   for(int d=9;d<p;d+=2) corr[d]=1.0;
   for(int i=1;i<np&&primes[i]<p;i++){int q=primes[i]; double f=(double)(q-1)/(q-2);
     int lo=q>9?q:9; int d=p%q; if(d<lo){ d+= ((lo-d+q-1)/q)*q; }
     if(!(d&1)) d+=q;
     for(;d<p;d+=2*q){ if(comp[d]) corr[d]*=f; }
   }
   double parity=0,EC=0,runCore=0,runEC=0;
   for(int d=4;d<p;d++){
     if(!comp[d]) continue;
     double eps=(d&1)?1.0:-1.0;
     double ec=(d&1)? w[d]*(2*H[d]*corr[d]-2):0;
     parity+=eps*w[d]; EC+=ec; runEC+=ec; runCore+=eps*w[d]+ec;
     if(runCore>lCoreD){lCoreD=runCore;laCoreP=p;laCoreD=d;}
     if(runEC>lECD){lECD=runEC;laECP=p;laECD=d;}
   }
   if(p>=11&&EC>lEC){lEC=EC;laEC=p;}
   if(p>=5&&parity+EC>lCore){lCore=parity+EC;laCore=p;}
  }
  #pragma omp critical
  {
   if(lEC>bestEC){bestEC=lEC;argEC=laEC;}
   if(lCore>bestCore){bestCore=lCore;argCore=laCore;}
   if(lCoreD>bestCoreD){bestCoreD=lCoreD;argCoreP=laCoreP;argCoreD=laCoreD;}
   if(lECD>bestECD){bestECD=lECD;argECP=laECP;argECD=laECD;}
  }
  free(corr);
 }
 printf("N=%d primes=%d time=%.1fs\nmax E_C(p)=%.10f at p=%d\nmax core(p)=%.10f at p=%d\nmax_{D<=p} core(D)=%.10f at p=%d D=%d\nmax_{D<=p} E_C(D)=%.10f at p=%d D=%d\n",
  N,np,omp_get_wtime()-t0,bestEC,argEC,bestCore,argCore,bestCoreD,argCoreP,argCoreD,bestECD,argECP,argECD);
 return 0;
}
