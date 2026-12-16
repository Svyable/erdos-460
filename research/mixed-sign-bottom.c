#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
int main(){
 int N=200000,S=100000;
 int *spf=calloc(N+1,4); char*ispr=malloc(N+1);
 for(int i=0;i<=N;i++)ispr[i]=1; ispr[0]=ispr[1]=0;
 for(int i=2;i<=N;i++){ if(ispr[i]){spf[i]=i; if((long)i*i<=N) for(long j=(long)i*i;j<=N;j+=i){ispr[j]=0; if(!spf[j])spf[j]=i;}} }
 for(int i=2;i<=N;i++) if(!spf[i]) spf[i]=i;
 double *a=malloc((N+1)*8),*H=malloc((N+1)*8),*u=malloc((N+1)*8),*pref=malloc((N+1)*8),av=1,hv=1;
 a[0]=a[1]=1; H[0]=H[1]=H[2]=1;
 for(int d=2;d<=N;d++){ if(ispr[d]){av*=1-1.0/d; if(d>2)hv*=1-1.0/((d-1.0)*(d-1.0));} a[d]=av; H[d]=hv; }
 u[0]=0; pref[0]=0;
 for(int d=1;d<=N;d++){ u[d]=2*H[d]*a[d]/d; pref[d]=pref[d-1]+(d%2?u[d]:0); }
 double total=0,top[5]={0}; int tops[5]={0};
 for(int s=3;s<S;s+=2){
   int x=s,L=0; double c=1; int sq=1;
   while(x>1){int q=spf[x],cnt=0; while(x%q==0){x/=q;cnt++;} if(cnt>1)sq=0; c*=1.0/(q-2); if(q>L)L=q;}
   if(!sq) continue;
   int m=L; while(gcd(m,s)!=1) m+=2;
   double exc=u[m]-(pref[m]-pref[L-1])/s;
   if(exc>0){ total+=c*exc;
     for(int i=0;i<5;i++) if(c*exc>top[i]){for(int j=4;j>i;j--){top[j]=top[j-1];tops[j]=tops[j-1];} top[i]=c*exc;tops[i]=s;break;}
   }
 }
 printf("sum_{odd sqfree s<100000} c_s*(worst bottom excess)_+ = %.12f\n",total);
 for(int i=0;i<5;i++) printf(" top s=%d contrib=%.8f\n",tops[i],top[i]);
 double Sp=0; for(int l=3;l<=N;l++) if(ispr[l]) Sp+=a[l]/l*(2*H[l]-1);
 printf("S_partial(l<=200000)=%.12f  -1/4+S=%.12f\n",Sp,-0.25+Sp);
 double par=0; for(int d=2;d<2000;d++) par+=(d%2?1:-1)*a[d]/d;
 printf("parity_A(d<2000)=%.12f\n",par);
 return 0;
}
