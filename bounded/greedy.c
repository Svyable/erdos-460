// Greedy (includeZero=true) sums for given n: total, proper, rough, and rough below n^(1/4).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <limits.h>
static uint32_t *spf; static long LIM;
void build(long L){ LIM=L; spf=calloc(L+1,4); for(long i=2;i<=L;i++) if(!spf[i]){ for(long j=i;j<=L;j+=i) if(!spf[j]) spf[j]=i; } }
int main(int argc,char**argv){
  long L=atol(argv[1]); build(L);
  char*used=malloc(L+1);
  for(int k=2;k<argc;k++){ long n=atol(argv[k]); if(n>L){printf("skip %ld\n",n);continue;}
    for(long i=0;i<=n;i++) used[i]=0;
    long m=n; while(m>1){long p=spf[m]; used[p]=1; while(m%p==0)m/=p;}   // a0=0
    m=n-1; while(m>1){long p=spf[m]; used[p]=1; while(m%p==0)m/=p;}   // a1=1
    double tot=1, prop=0, rough=1, rw=1; long A=(long)pow((double)n,0.25); long cnt=1;
    for(long t=2;t<n;t++){ long mm=n-t; int ok=1; long x=mm; long minp=mm>1?spf[mm]:LONG_MAX;
      while(x>1){ long p=spf[x]; if(used[p]){ok=0;break;} while(x%p==0)x/=p; }
      if(!ok) continue; cnt++;
      x=mm; while(x>1){long p=spf[x]; used[p]=1; while(x%p==0)x/=p;}
      tot+=1.0/t; if(minp<=t) prop+=1.0/t; else { rough+=1.0/t; if(t<=A) rw+=1.0/t; }
    }
    // independent check: forced rough sum (Chojecki)
    double ch=0; for(long t=1;t<n;t++){ long mm=n-t; long minp= mm>1?spf[mm]:LONG_MAX; if(minp>t) ch+=1.0/t; }
    printf("n=%ld terms=%ld total=%.4f proper=%.4f rough=%.4f chojecki=%.4f rough_a<=n^1/4 minus a=1: %.4f  loglog n=%.3f\n",n,cnt,tot,prop,rough,ch,rw-1,log(log(n)));
    fflush(stdout);
  }}
