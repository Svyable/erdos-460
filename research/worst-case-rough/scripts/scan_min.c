/* Exhaustive direct scan of truncated rough weights for all n in [2,N].
   W4(n) = rough weight over a <= floor(n^(1/4)); W3 over a <= floor(n^(1/3)).
   For each n, mark killed a: prime p kills a>=p with a = n (mod p). Direct and exact.
   usage: scan_min N outprefix [omp threads irrelevant]
   Output: outprefix_scan.csv (n,A4,W4,A3,W3) for all n; block minima computed separately.
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static int *primes, np;
static void gen(int lim){ char*c=calloc(lim+1,1); primes=malloc(sizeof(int)*(lim+2)); np=0;
  for(int i=2;i<=lim;i++) if(!c[i]){ primes[np++]=i; for(long j=(long)i*i;j<=lim;j+=i) c[j]=1;} free(c);}
int main(int argc,char**argv){
  long N=atol(argv[1]); const char*pre=argv[2];
  long Amax=(long)pow((double)N,1.0/3.0)+3; gen(Amax+1);
  char fn[512]; snprintf(fn,sizeof fn,"%s_scan.csv",pre);
  FILE*f=fopen(fn,"w"); fprintf(f,"n,A4,W4,A3,W3\n");
  /* buffer output per chunk for parallel */
  long CH=100000;
  for(long n0=2;n0<=N;n0+=CH){
    long n1=n0+CH-1; if(n1>N) n1=N; long cnt=n1-n0+1;
    char **lines=malloc(sizeof(char*)*cnt);
    #pragma omp parallel
    {
      char *dead=malloc(Amax+2);
      #pragma omp for schedule(dynamic,256)
      for(long n=n0;n<=n1;n++){
        long A4=(long)(pow((double)n,0.25)); while((A4+1)*(A4+1)*(A4+1)*(A4+1)<=n) A4++; while(A4*A4*A4*A4>n && A4>1) A4--;
        long A3=(long)(pow((double)n,1.0/3.0)); while((A3+1)*(A3+1)*(A3+1)<=n) A3++; while(A3*A3*A3>n && A3>1) A3--;
        memset(dead,0,A3+1);
        for(int i=0;i<np;i++){ long p=primes[i]; if(p>A3) break; long r=n%p; long a=(r==0)?p:r; if(a<p) a+=p; for(;a<=A3;a+=p) dead[a]=1; }
        double w4=0,w3=0;
        for(long a=1;a<=A3;a++) if(!dead[a]){ double w=1.0/a; w3+=w; if(a<=A4) w4+=w; }
        char buf[96]; snprintf(buf,sizeof buf,"%ld,%ld,%.6f,%ld,%.6f\n",n,A4,w4,A3,w3);
        lines[n-n0]=strdup(buf);
      }
      free(dead);
    }
    for(long i=0;i<cnt;i++){ fputs(lines[i],f); free(lines[i]); }
    free(lines);
  }
  fclose(f); return 0;
}
