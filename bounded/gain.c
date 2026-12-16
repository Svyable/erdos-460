// Exact profinite-model gain from choosing n mod z# (one residue r_p per prime p<=z),
// primes p>z treated as independent uniform residues.
// E_r(D) = sum_{2<=a<=D} (1/a) * [a avoids r_p for all p<=min(a,z)] * prod_{z<p<=a}(1-1/p)
// Computes min_r, mean_r, value at r=0 (primorial), and argmin, via axis-wise transforms.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
int main(int argc,char**argv){
  int z=atoi(argv[1]); long D=atol(argv[2]);
  int P[32],np=0; for(int p=2;p<=z;p++){int ok=1;for(int q=2;q*q<=p;q++)if(p%q==0)ok=0; if(ok)P[np++]=p;}
  long M=1; for(int i=0;i<np;i++) M*=P[i];
  // prime sieve up to D
  char*comp=calloc(D+1,1); for(long i=2;i*i<=D;i++) if(!comp[i]) for(long j=i*i;j<=D;j+=i) comp[j]=1;
  double*S=calloc(M,sizeof(double));
  double g=1.0; // prod_{z<p<=a}(1-1/p)
  for(long a=z+1;a<=D;a++){ if(!comp[a]) g*=1.0-1.0/a; S[a%M]+=g/a; }
  // mixed radix: index c = CRT; we transform over each prime axis using c mod M decomposition.
  // Represent residue r in Z/M; for axis p, the classes c with same residues mod other primes:
  // step through via c -> c + M/p * k * inv ... simpler: map to mixed-radix array.
  // Build array A indexed by digits (c mod p_i) in mixed radix.
  double*A=calloc(M,sizeof(double));
  for(long c=0;c<M;c++){ long idx=0; for(int i=np-1;i>=0;i--) idx=idx*P[i]+ (c%P[i]); A[idx]+=S[c]; }
  // idx = d0 + p0*(d1 + p1*(d2+...)) where di = c mod Pi
  long stride=1;
  double*buf=malloc(sizeof(double)*64);
  for(int i=0;i<np;i++){ int p=P[i];
    for(long base=0;base<M;base++){ // base with digit i == 0
      if((base/stride)%p) continue;
      double tot=0; for(int k=0;k<p;k++) tot+=A[base+k*stride];
      for(int k=0;k<p;k++) buf[k]=tot-A[base+k*stride];
      for(int k=0;k<p;k++) A[base+k*stride]=buf[k];
    }
    stride*=p; }
  // add small a (2..z): need avoid r_p for p<=a
  double mn=1e18,mx=-1,mean=0; long arg=-1; double v0=0;
  for(long idx=0;idx<M;idx++){
    double v=A[idx]; long t=idx; int dig[32]; for(int i=0;i<np;i++){dig[i]=t%P[i];t/=P[i];}
    for(int a=2;a<=z;a++){ int ok=1; for(int i=0;i<np&&P[i]<=a;i++) if(a%P[i]==dig[i]) {ok=0;break;} if(ok) v+=1.0/a; }
    mean+=v; if(v<mn){mn=v;arg=idx;} if(v>mx)mx=v; if(idx==0)v0=v;
  }
  mean/=M;
  // reconstruct residue r mod M from digits of arg
  long t=arg; long r=0; for(int i=0;i<np;i++){ int d=t%P[i]; t/=P[i]; // find r: CRT brute
  }
  // brute CRT
  int dig[32]; t=arg; for(int i=0;i<np;i++){dig[i]=t%P[i];t/=P[i];}
  for(long c=0;c<M;c++){int ok=1;for(int i=0;i<np;i++) if(c%P[i]!=dig[i]){ok=0;break;} if(ok){r=c;break;}}
  { long r12=12%M; long id=0; for(int i=np-1;i>=0;i--) id=id*P[i]+(r12%P[i]); double v=A[id]; long t2=id; int dg[32]; for(int i=0;i<np;i++){dg[i]=t2%P[i];t2/=P[i];} for(int a=2;a<=z;a++){int ok=1; for(int i=0;i<np&&P[i]<=a;i++) if(a%P[i]==dg[i]){ok=0;break;} if(ok) v+=1.0/a;} printf("r=12: %.5f\n",v);}
  printf("z=%d M=%ld D=%ld  mean=%.5f  primorial(r=0)=%.5f  min=%.5f at r=%ld  max=%.5f  gain(mean-min)=%.5f\n",z,M,D,mean,v0,mn,r,mx,mean-mn);
  return 0;}
