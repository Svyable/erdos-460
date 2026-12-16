#include <stdio.h>
#include <stdlib.h>
#include <math.h>
// Exact pair formula evaluation (double; margins reported).
// For odd prime p, cumulative over d=2..Dmax:
//  rowC = sum_{comp d} Cov(Ip,Id)/d   (RS: <=0)
//  rowA = sum_{all d}  Cov/d
//  rowP = sum_{prime d} Cov/d
//  core = rowC at D=p (composites d<=p); also max rowC over D<p
// Cov: opposite parity -> -a_p a_d ; d=p -> a_p(1-a_p);
//      same parity d!=p -> a_p a_d (2 H(min) corr - 1),
//      corr = prod_{2<q<=min, q|p-d} (q-1)/(q-2)
int main(int argc,char**argv){
 int D=argc>1?atoi(argv[1]):30000;
 int *spf=calloc(D+1,4); char*ispr=malloc(D+1);
 for(int i=0;i<=D;i++)ispr[i]=1; ispr[0]=ispr[1]=0;
 for(int i=2;i<=D;i++){ if(ispr[i]){spf[i]=i; if((long)i*i<=D) for(long j=(long)i*i;j<=D;j+=i){ispr[j]=0; if(!spf[j])spf[j]=i;}} }
 for(int i=2;i<=D;i++) if(!spf[i]) spf[i]=i;
 double *a=malloc((D+1)*8),*H=malloc((D+1)*8),av=1,hv=1;
 a[0]=a[1]=1; H[0]=H[1]=H[2]=1;
 for(int d=2;d<=D;d++){ if(ispr[d]){av*=1-1.0/d; if(d>2)hv*=1-1.0/((d-1.0)*(d-1.0));} a[d]=av; H[d]=hv; }
 double worstC=-1e9,worstA=-1e9,worstPgt=-1e9,worstCore=-1e9,worstCoreNorm=-1e9,minP=1e9;
 int wpC=0,wDC=0,wpA=0,wDA=0,wpCore=0,wpCN=0;
 // worst nontrivial: D>=4 (rowC=0 at D<4 trivially)
 double worstC4=-1e9; int wpC4=0,wDC4=0;
 for(int p=3;p<=D;p++) if(ispr[p]){
  double rowC=0,rowA=0,rowP=0;
  for(int d=2;d<=D;d++){
   double cov;
   if(d==p) cov=a[p]*(1-a[p]);
   else if( (p-d)&1 ) cov=-a[p]*a[d];
   else { int mn=p<d?p:d; int h=abs(p-d),x=h; double corr=1;
     while(x>1){int q=spf[x]; while(x%q==0)x/=q; if(q>2&&q<=mn)corr*=(q-1.0)/(q-2);}
     cov=a[p]*a[d]*(2*H[mn]*corr-1); }
   double term=cov/d; rowA+=term;
   if(ispr[d]) rowP+=term; else rowC+=term;
   if(d>=p){
     if(rowC>worstC){worstC=rowC;wpC=p;wDC=d;}
     if(d>=4&&rowC>worstC4){worstC4=rowC;wpC4=p;wDC4=d;}
     if(rowA>worstA){worstA=rowA;wpA=p;wDA=d;}
     if(rowP<minP)minP=rowP;
   }
   if(d==p){ // core complete (composites <=p)
     if(rowC>worstCore){worstCore=rowC;wpCore=p;}
     double norm=rowC/a[p];
     if(norm>worstCoreNorm){worstCoreNorm=norm;wpCN=p;}
   }
  }
 }
 printf("Dmax=%d\n",D);
 printf("max rowC over odd p<=D<=Dmax: %.12f at p=%d D=%d\n",worstC,wpC,wDC);
 printf("max rowC (D>=4): %.12f at p=%d D=%d\n",worstC4,wpC4,wDC4);
 printf("max rowA over odd p<=D: %.12f at p=%d D=%d\n",worstA,wpA,wDA);
 printf("min rowP over odd p<=D: %.12f\n",minP);
 printf("max core rowC(D=p): %.12f at p=%d ; max core/a_p: %.12f at p=%d\n",worstCore,wpCore,worstCoreNorm,wpCN);
 return 0;
}
