// bands.c: per-band rough counts and smallest-killer attribution for one n.
// usage: bands n X   -> CSV rows: n,k,A,cnt,rough,c0,c1,c2,c3,T3,wsum
// a ranges over [1,X] (X < n). spf[a] = least prime p<=X with p | n-a.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
int main(int argc,char**argv){
  uint64_t n=strtoull(argv[1],0,10); long X=atol(argv[2]); if((uint64_t)X>=n) X=(long)(n-1);
  char*comp=calloc(X+2,1); uint32_t*spf=calloc(X+2,4);
  for(long i=2;(long)i*i<=X;i++) if(!comp[i]) for(long j=i*i;j<=X;j+=i) comp[j]=1;
  for(long p=2;p<=X;p++) if(!comp[p]){ long r=(long)(n%p); long a=r?r:p; for(;a<=X;a+=p) if(!spf[a]) spf[a]=p; }
  double L=log((double)n);
  for(int k=0;(1L<<k)<=X;k++){
    long A=1L<<k, B=2*A; long hi=B-1; if(hi>X) hi=X;
    long cnt=0,rough=0,c[4]={0,0,0,0},T3=0; double w=0; double sA=sqrt((double)A);
    double b0=L, b1=fmax(L,sA), b2=fmax(b1,(double)A);
    for(long a=A;a<=hi;a++){ cnt++; uint32_t p=spf[a];
      if(p==0||p>a){ rough++; w+=1.0/a; }
      else { if(p<=b0)c[0]++; else if(p<=b1)c[1]++; else if(p<=b2)c[2]++; else c[3]++; } }
    for(long p=A+1;p<B && p<=X;p++) if(!comp[p] && p>=2){ long a=p+(long)(n%p); if(a<B && a<=hi) T3++; }
    printf("%llu,%d,%ld,%ld,%ld,%ld,%ld,%ld,%ld,%ld,%.10f\n",(unsigned long long)n,k,A,cnt,rough,c[0],c[1],c[2],c[3],T3,w);
  }
  return 0; }
