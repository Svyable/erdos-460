// rosser.c: Rosser-Iwaniec linear-sieve (beta=2) LOWER-bound weights of level D = A^(2+eta),
// sifting primes p < z = 2A, on the interval I = (n-2A, n-A].
// lambda_d = mu(d) for d = p1>p2>...>pr (p_i < z) with p1...p_{m-1} p_m^3 < D for every EVEN m <= r.
// For each n (stdin) prints: n A eta S sumtheta main R Rsmall Rlarge A/logA
//   S      = #{m in I : no prime < z divides m}
//   sumtheta = sum_{m in I} sum_{d | (m,P), d in D-} mu(d) = sum_d lambda_d |I_d|   (<= S pointwise)
//   main   = A * sum_{d in D-} mu(d)/d   (computed once by enumeration)
//   R      = sumtheta - main = sum_d lambda_d r_d;  Rsmall = part with d <= A; Rlarge = R - Rsmall
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static int *P; static int np; static long double Dlev; static long double msum; static long long cnt;
static long *smalld; static int *smallmu; static long nsmall, capsmall; static long A;
static void dfs(long double prod,int idx,int depth,int sign){
  // extend with primes P[i], i < idx (P ascending, so we go to smaller primes)
  for(int i=idx-1;i>=0;i--){ long double p=P[i]; int r=depth+1;
    if((r%2)==0 && prod*p*p*p>=Dlev) continue;  // even position constraint (smaller p may still pass)
    long double d=prod*p; int s=-sign; msum+= s/d; cnt++;
    if(d<=A){ if(nsmall==capsmall){capsmall=capsmall?2*capsmall:1024; smalld=realloc(smalld,capsmall*sizeof(long)); smallmu=realloc(smallmu,capsmall*sizeof(int));} smalld[nsmall]=(long)d; smallmu[nsmall]=s; nsmall++; }
    dfs(d,i,r,s); }
}
static int inDminus(int*ps,int k){ // ps descending
  long double prod=1; for(int m=1;m<=k;m++){ long double p=ps[m-1]; if(m%2==0 && prod*p*p*p>=Dlev) return 0; prod*=p; } return 1; }
int main(int c,char**v){ A=atol(v[1]); double eta=atof(v[2]); long z=2*A; Dlev=powl((long double)A,2.0L+eta);
  char*comp=calloc(z+1,1); P=malloc(sizeof(int)*z); np=0;
  for(long i=2;i<z;i++){ if(!comp[i]){P[np++]=i; for(long j=i*i;j<z;j+=i) comp[j]=1;} }
  msum=1; cnt=1; nsmall=0; capsmall=0; dfs(1,np,0,1);
  double V=1; for(int i=0;i<np;i++) V*=1-1.0/P[i];
  fprintf(stderr,"A=%ld eta=%.2f z=%ld D=%.3Le #d=%lld sum mu/d=%.6Le V(z)=%.6e ratio(f-proxy)=%.4Lf nsmall=%ld\n",A,eta,z,Dlev,cnt,msum,V,msum/V,nsmall);
  unsigned long long n; int ps[64];
  while(scanf("%llu",&n)==1){ long S=0; double sumth=0;
    for(unsigned long long m=n-2*A+1;m<=n-A;m++){ unsigned long long t=m; int k=0;
      for(int i=0;i<np;i++){ if(t%P[i]==0){ ps[k++]=P[i]; } }
      if(k==0){S++;}
      // reverse to descending
      for(int i=0;i<k/2;i++){int x=ps[i];ps[i]=ps[k-1-i];ps[k-1-i]=x;}
      // subsets in order-preserving manner
      double th=0; int sub[64];
      for(long msk=0;msk<(1L<<k);msk++){ int kk=0; for(int i=0;i<k;i++) if(msk>>i&1) sub[kk++]=ps[i];
        if(inDminus(sub,kk)) th+=(kk%2)?-1:1; }
      sumth+=th; }
    double main_=(double)(A*msum); double R=sumth-main_; double Rs=0;
    for(long j=0;j<nsmall;j++){ long d=smalld[j]; long cntd=(long)((n-A)/d)-(long)((n-2*A)/d); Rs+=smallmu[j]*(cntd-(double)A/d); }
    printf("%llu %ld %.2f %ld %.1f %.3f %.3f %.3f %.3f %.3f\n",n,A,eta,S,sumth,main_,R,Rs,R-Rs,A/log((double)A));
    fflush(stdout); }
  return 0; }
