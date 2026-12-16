/* Truncated rough weight for one n given as a decimal string (big n allowed).
   R(n; A) = sum_{1<=a<=A} 1/a * 1[ n ≢ a (mod p) for all primes p<=a ].
   Records, for every killed a, the SMALLEST prime p<=a with n = a (mod p)
   (least-prime killer), and band weights over doubling bands.
   Also reports survivors of the small primes p<=log n (for large-prime alignment test).
   usage: rough_res A n_decimal [label]
   Output: one SUMMARY line, BAND lines, KILL lines (killer-size buckets per band), ALIGN lines.
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef uint64_t u64;
static int *primes; static int np;
static void gen(int lim){ char*c=calloc(lim+1,1); primes=malloc(sizeof(int)*(lim+2)); np=0;
  for(int i=2;i<=lim;i++) if(!c[i]){ primes[np++]=i; for(long j=(long)i*i;j<=lim;j+=i) c[j]=1;} free(c);}
static u64 modstr(const char*s, u64 p){ u64 r=0; for(;*s;s++){ if(*s<'0'||*s>'9') continue; r=(r*10+(u64)(*s-'0'))%p;} return r; }
static double logn_decimal(const char*s){ while(*s=='0') s++; int len=strlen(s); int k=len<18?len:18; char b[20]; strncpy(b,s,k); b[k]=0; return log(atof(b)) + (len-k)*log(10.0); }
#define NB 64
#define NK 5
int main(int argc,char**argv){
  if(argc<3){fprintf(stderr,"usage: rough_res A n [label]\n");return 2;}
  long A=atol(argv[1]); const char*ns=argv[2]; const char*lab=argc>3?argv[3]:"";
  double lnn=logn_decimal(ns); double logn=lnn; /* natural log n */
  if(A>200000000L){fprintf(stderr,"A too large\n");return 4;}
  gen((int)A+1);
  int *kill=malloc(sizeof(int)*(A+2)); int *smallsurv=malloc(sizeof(int)*(A+2));
  for(long a=0;a<=A;a++){kill[a]=0; smallsurv[a]=1;}
  u64 *res=malloc(sizeof(u64)*np);
  for(int i=0;i<np;i++) res[i]=modstr(ns,(u64)primes[i]);
  /* primes ascending: first killer recorded is the smallest */
  for(int i=0;i<np;i++){
    long p=primes[i]; long r=(long)res[i];
    long a = r>=p? r : r; /* a = r mod p; start at smallest a>=p with a=r mod p */
    a = (r==0)? p : r; if(a<p) a+=p;
    for(; a<=A; a+=p){ if(!kill[a]) kill[a]=(int)p; if(p<=logn) smallsurv[a]=0; }
  }
  double W=0, Wsmall=0; long cnt=0;
  double band[NB]={0}, bandsmall[NB]={0}, bandpred[NB]={0}; long bandcnt[NB]={0};
  double killw[NB][NK]; long killc[NB][NK]; memset(killw,0,sizeof killw); memset(killc,0,sizeof killc);
  /* predicted baseline: prod_{p<=a}(1-1/p) */
  double *V=malloc(sizeof(double)*(A+2)); { double v=1; int pi=0; for(long a=1;a<=A;a++){ while(pi<np && primes[pi]<=a){ v*= (1.0-1.0/primes[pi]); pi++; } V[a]=v; } }
  double pred=0, predsml=0;
  for(long a=1;a<=A;a++){
    int j=63-__builtin_clzll((u64)a); if(j>=NB) j=NB-1;
    double w=1.0/a; double Ah=(double)(1L<<j)*1.5;
    bandpred[j]+=w*V[a]; pred+=w*V[a];
    if(!kill[a]){ W+=w; cnt++; band[j]+=w; bandcnt[j]++; }
    else {
      double p=kill[a]; double sA=sqrt((double)(1L<<j));
      int b; if(p<=logn) b=0; else if(p<=sA) b=1; else if(p<=(double)(1L<<j)) b=2; else if(p<=(double)(2L<<j)) b=3; else b=4;
      killw[j][b]+=w; killc[j][b]++;
    }
    if(smallsurv[a]){ Wsmall+=w; bandsmall[j]+=w; }
  }
  printf("SUMMARY label=%s A=%ld logn=%.4f llln=%.4f W=%.6f terms=%ld pred=%.6f Wsmall=%.6f ratio=%.4f\n",lab,A,lnn,log(lnn),W,cnt,pred,Wsmall,W/pred);
  for(int j=0;j<NB;j++){
    long lo=j?(1L<<j)+1:1, hi=2L<<j; if(lo>A) break; if(hi>A) hi=A;
    printf("BAND label=%s j=%d lo=%ld hi=%ld w=%.6f pred=%.6f cnt=%ld smallsurv_w=%.6f kill_le_logn=%.6f kill_logn_sqrtA=%.6f kill_sqrtA_A=%.6f kill_A_2A=%.6f kill_gt_2A=%.6f\n",
      lab,j,lo,hi,band[j],bandpred[j],bandcnt[j],bandsmall[j],killw[j][0],killw[j][1],killw[j][2],killw[j][3],killw[j][4]);
  }
  return 0;
}
