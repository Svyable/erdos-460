// adversary.c: exact R_X(n) = sum_{a<=X, P^-(n-a)>a} 1/a for every n in (N,2N].
// usage: adversary N X  -> prints mean, min, the 12 smallest (n, R_X) and band profile of argmin
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int c,char**v){ long N=atol(v[1]),X=atol(v[2]); long M=2*N+1;
  uint32_t*spf=calloc(M+1,4); for(long i=2;i<=M;i++) if(!spf[i]) for(long j=i;j<=M;j+=i) if(!spf[j]) spf[j]=i;
  double*R=malloc(sizeof(double)*(N+1)); double s=0;
  for(long n=N+1;n<=2*N;n++){ double r=0; for(long a=1;a<=X&&a<n;a++){ long m=n-a; if(m==1||spf[m]>a) r+=1.0/a; } R[n-N]=r; s+=r; }
  printf("mean %.6f\n",s/N);
  for(int t=0;t<12;t++){ long bi=-1; for(long i=1;i<=N;i++) if(R[i]>=0 && (bi<0||R[i]<R[bi])) bi=i;
    long n=N+bi; printf("min%d n=%ld R=%.6f factors:",t,n,R[bi]); long m=n; while(m>1){printf(" %u",spf[m]); m/=spf[m];} printf("\n");
    if(t==0){ for(long A=1;A<=X;A*=2){ double w=0; for(long a=A;a<2*A&&a<=X;a++){ long mm=n-a; if(mm==1||spf[mm]>a) w+=1.0/a;} printf("  band A=%ld w=%.5f\n",A,w);} }
    R[bi]=-1; }
  return 0; }
