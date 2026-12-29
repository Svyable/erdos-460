// model.c: budget model. Residues r_p for primes p<=y are free; primes q>y kill independently.
// weight(a) = (1/a) prod_{y<q<=a}(1-1/q) if a avoids r_p mod p for all p<=min(y,a), else 0.
// Exhaustive over all residue vectors. usage: model y X
#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){ int y=atoi(v[1]); long X=atol(v[2]);
  char*comp=calloc(X+2,1); for(long i=2;i*i<=X;i++) if(!comp[i]) for(long j=i*i;j<=X;j+=i) comp[j]=1;
  int P[20],np=0; for(int p=2;p<=y;p++) if(!comp[p]) P[np++]=p;
  double*w=malloc(sizeof(double)*(X+1)); double prod=1; for(long a=1;a<=X;a++){ if(a>y && !comp[a] && a>=2) prod*=1.0-1.0/a; w[a]=prod/a; }
  long total=1; for(int i=0;i<np;i++) total*=P[i];
  double best=1e9,worst=0,sum=0,zero=0; long bestv=0; int r[20];
  for(long v2=0;v2<total;v2++){ long t=v2; for(int i=0;i<np;i++){ r[i]=t%P[i]; t/=P[i]; }
    double s=0; for(long a=1;a<=X;a++){ int ok=1; for(int i=0;i<np&&P[i]<=a;i++) if(a%P[i]==r[i]){ok=0;break;} if(ok) s+=w[a]; }
    sum+=s; if(v2==0) zero=s; if(s<best-1e-12){best=s;bestv=v2;} if(s>worst) worst=s; }
  printf("y=%d X=%ld vectors=%ld zero=%.6f min=%.6f argmin=",y,X,total,zero,best); long t=bestv; for(int i=0;i<np;i++){printf("%ld%s",t%P[i],i<np-1?",":""); t/=P[i];} printf(" mean=%.6f max=%.6f\n",sum/total,worst);
  return 0; }
