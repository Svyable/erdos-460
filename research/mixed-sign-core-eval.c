#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
// exact-formula evaluation for given primes p (args), D=p core + max over D<=p
int main(int argc,char**argv){
 int N=0; for(int i=1;i<argc;i++){int p=atoi(argv[i]); if(p>N)N=p;}
 char *comp=calloc(N+1,1); int *primes=malloc((N+1)*sizeof(int)); int np=0;
 for(int i=2;i<=N;i++){ if(!comp[i]){primes[np++]=i; if((long long)i*i<=N) for(long long j=1LL*i*i;j<=N;j+=i) comp[j]=1; } }
 // a_d,H_d,w_d,u_d
 double *a=malloc((N+1)*sizeof(double)),*H=malloc((N+1)*sizeof(double)),*w=malloc((N+1)*sizeof(double));
 double ca=1.0,ch=1.0; int pi=0;
 for(int d=0;d<=N;d++){
   while(pi<np && primes[pi]<=d){int q=primes[pi++]; ca*=1.0-1.0/q; if(q>2) ch*=1.0-1.0/((double)(q-1)*(q-1));}
   a[d]=ca; H[d]=ch; w[d]= d? ca/d:0;
 }
 for(int ai=1;ai<argc;ai++){
  int p=atoi(argv[ai]);
  double *corr=malloc(p*sizeof(double)); for(int d=0;d<p;d++) corr[d]=1.0;
  for(int i=1;i<np && primes[i]<p;i++){int q=primes[i]; double f=(double)(q-1)/(q-2);
    int lo=q>3?q:3; int d=p%q; if(d<lo) d+= ((lo-d+q-1)/q)*q;
    if(!(d&1)) d+=q;
    for(;d<p;d+=2*q){ corr[d]*=f; }
  }
  double parityC=0,EC=0,parityA=0,EA=0,g=-0.25+(1-a[p])/p;
  double runCore=0,maxCore=-1e9; int argmaxCore=0; double runEC=0,maxEC=-1e9; int argmaxEC=0;
  for(int d=1;d<p;d++){
    int iscomp = d>1 && comp[d];
    double eps = (d&1)?1.0:-1.0;
    parityA += eps*w[d];
    if(d&1) EA += w[d]*(2*H[d]*corr[d]-2);
    if(iscomp){
      parityC += eps*w[d];
      double ec = (d&1)? w[d]*(2*H[d]*corr[d]-2):0;
      EC += ec; runEC += ec;
      if(runEC>maxEC){maxEC=runEC;argmaxEC=d;}
      runCore += eps*w[d]+ec;
      if(d>=4 && runCore>maxCore){maxCore=runCore;argmaxCore=d;}
    }
    if(d>2 && !comp[d]) g += w[d]*(2*H[d]-1); // odd prime l<p, corr>=1 lower bound term (note: this is sum in g)
  }
  double rowA = parityA+EA+(1-a[p])/p;
  printf("p=%d a_p=%.6f parityC=%.6f E_C=%.6f core=%.6f maxCoreD=%d:%.6f maxEC_D=%d:%.6f parityA=%.6f E_A=%.6f rowA=%.6f g=%.6f rowA-g=%.6f\n",
    p,a[p],parityC,EC,parityC+EC,argmaxCore,maxCore,argmaxEC,maxEC,parityA,EA,rowA,g,rowA-g);
  free(corr);
 }
 return 0;
}
