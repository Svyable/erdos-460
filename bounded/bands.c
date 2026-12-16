// Model expected rough weight per dyadic band [2^k,2^{k+1}) for residue r mod z#, primes>z random.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int argc,char**argv){ int z=atoi(argv[1]); long D=atol(argv[2]);
 int P[32],np=0; for(int p=2;p<=z;p++){int ok=1;for(int q=2;q*q<=p;q++)if(p%q==0)ok=0; if(ok)P[np++]=p;}
 char*comp=calloc(D+1,1); for(long i=2;i*i<=D;i++) if(!comp[i]) for(long j=i*i;j<=D;j+=i) comp[j]=1;
 int nr=argc-3; printf("band      mean ");
 for(int j=0;j<nr;j++) printf(" r=%-10s",argv[3+j]); printf("\n");
 double tot[16]={0},tm=0;
 for(int k=1;(1L<<k)<=D;k++){ long lo=1L<<k, hi=(1L<<(k+1)); if(hi>D+1)hi=D+1;
   double m=0,v[16]={0};
   for(long a=lo;a<hi;a++){ double g=1.0/a; double pr=1; // prod_{p<=a}(1-1/p) and prod_{z<p<=a}
     // compute products incrementally is easier globally; do naive with static
     static double gall=1, gz=1; static long last=1;
     for(long b=last+1;b<=a;b++) if(!comp[b]){ gall*=1-1.0/b; if(b>z) gz*=1-1.0/b; }
     last=a;
     m+=g*gall;
     for(int j=0;j<nr;j++){ long r=atol(argv[3+j]); int ok=1; for(int i=0;i<np&&P[i]<=a;i++) if(a%P[i]==r%P[i]){ok=0;break;} if(ok) v[j]+=g*gz; }
   }
   tm+=m; printf("[2^%-2d) %8.4f",k,m); for(int j=0;j<nr;j++){tot[j]+=v[j]; printf(" %12.4f",v[j]);} printf("\n");
 }
 printf("total    %8.4f",tm); for(int j=0;j<nr;j++) printf(" %12.4f",tot[j]); printf("\n");
}
