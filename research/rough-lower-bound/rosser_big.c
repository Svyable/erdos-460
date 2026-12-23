// rosser_big.c: same quantities as rosser.c, but n is an arbitrary-size decimal integer (stdin, one per line).
// Only n mod p (p < 2A) and n mod d (d <= A) are needed. Factor pattern of m in I found by sieving.
// Output per n: digits A eta S sumtheta main R Rsmall Rlarge A/logA
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
static int *P; static int np; static long double Dlev; static long double msum; static long long cnt;
static long *smalld; static int *smallmu; static long nsmall, capsmall; static long A;
static void dfs(long double prod,int idx,int depth,int sign){
  for(int i=idx-1;i>=0;i--){ long double p=P[i]; int r=depth+1;
    if((r%2)==0 && prod*p*p*p>=Dlev) continue;
    long double d=prod*p; int s=-sign; msum+= s/d; cnt++;
    if(d<=A){ if(nsmall==capsmall){capsmall=capsmall?2*capsmall:1024; smalld=realloc(smalld,capsmall*sizeof(long)); smallmu=realloc(smallmu,capsmall*sizeof(int));} smalld[nsmall]=(long)d; smallmu[nsmall]=s; nsmall++; }
    dfs(d,i,r,s); } }
static int inDminus(int*ps,int k){ long double prod=1; for(int m=1;m<=k;m++){ long double p=ps[m-1]; if(m%2==0 && prod*p*p*p>=Dlev) return 0; prod*=p; } return 1; }
static uint64_t smod(const char*s,uint64_t q){ uint64_t r=0; for(;*s;s++) if(*s>='0'&&*s<='9') r=(r*10+(*s-'0'))%q; return r; }
int main(int c,char**v){ A=atol(v[1]); double eta=atof(v[2]); long z=2*A; Dlev=powl((long double)A,2.0L+eta);
  char*comp=calloc(z+1,1); P=malloc(sizeof(int)*z); np=0;
  for(long i=2;i<z;i++){ if(!comp[i]){P[np++]=i; for(long j=i*i;j<z;j+=i) comp[j]=1;} }
  msum=1; cnt=1; nsmall=0; capsmall=0; dfs(1,np,0,1);
  static char buf[100000]; int *nf=calloc(A+1,sizeof(int)); int (*pf)[24]=malloc(sizeof(int[24])*(A+1));
  while(fgets(buf,sizeof buf,stdin)){ size_t L=strlen(buf); while(L&&(buf[L-1]=='\n'||buf[L-1]=='\r')) buf[--L]=0; if(!L) continue;
    memset(nf,0,sizeof(int)*(A+1));
    // I = (n-2A, n-A]: m_j = n-2A+j, j=1..A.  p | m_j  <=>  j = (2A - n mod p) mod p
    for(int i=np-1;i>=0;i--){ long p=P[i]; long r=(long)smod(buf,p); long j0=((2*A-r)%p+p)%p; if(j0==0) j0=p;
      for(long j=j0;j<=A;j+=p){ if(nf[j]<24) pf[j][nf[j]]=p; nf[j]++; } }   // descending primes order
    long S=0; double sumth=0; int sub[24];
    for(long j=1;j<=A;j++){ int k=nf[j]; if(k>24){fprintf(stderr,"too many factors\n"); return 1;} if(k==0){S++;}
      double th=0; for(long msk=0;msk<(1L<<k);msk++){ int kk=0; for(int t=0;t<k;t++) if(msk>>t&1) sub[kk++]=pf[j][t]; if(inDminus(sub,kk)) th+=(kk%2)?-1:1; }
      sumth+=th; }
    double main_=(double)(A*msum), R=sumth-main_, Rs=0;
    for(long t=0;t<nsmall;t++){ long d=smalld[t]; long r=(long)smod(buf,d); // count multiples of d among m_j: j = (2A - r) mod d, j in [1,A]
      long j0=((2*A-r)%d+d)%d; if(j0==0) j0=d; long cntd= (j0<=A)? (A-j0)/d+1 : 0; Rs+=smallmu[t]*(cntd-(double)A/d); }
    printf("%zu %ld %.2f %ld %.1f %.3f %.3f %.3f %.3f %.3f\n",L,A,eta,S,sumth,main_,R,Rs,R-Rs,A/log((double)A)); fflush(stdout); }
  return 0; }
