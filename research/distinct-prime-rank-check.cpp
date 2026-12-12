#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using u64=uint64_t;
static void ck(bool x){if(!x)throw runtime_error("verification failed");}
static bool prime(u64 p){
 if(p<2)return false;
 for(u64 j=2;j<=p/j;++j)if(p%j==0)return false;
 return true;
}
struct Counts{u64 selected=0, properFirst=0, chains=0, labels=0, primeAnchors=0;int maxrank=0;};
static Counts run(u64 n,int Y,bool verbose){
 int D=sqrtl(n-1);while(u64(D+1)*(D+1)<n)++D;while(u64(D)*D>=n)--D;
 vector<vector<int>> hits(D+1);
 vector<uint8_t> sieve(D+1,1),candidate(D+1),chosen(D+1),rough(D+1),L1(D+1);
 vector<int> owner(D+1),maxRejectRank(D+1),maxRejectRow(D+1),rank(D+1),link(D+1),via(D+1),outPrime(D+1),blockPrime(D+1),blockOwner(D+1);
 for(int p=2;p<=D;++p)if(sieve[p]){
  if(u64(p)*p<=u64(D))for(int j=p*p;j<=D;j+=p)sieve[j]=0;
  if(n%p)for(int d=n%p;d<=D;d+=p)hits[d].push_back(p);
 }
 vector<uint8_t> seen(D+1);
 Counts C;
 const bool anchorPrime=prime(n);
 C.primeAnchors=anchorPrime;
 int q=2;while(!prime(q)||n%q==0)++q;
 for(int d=1;d<=D;++d){
  candidate[d]=gcd(n,u64(d))==1;
  if(!candidate[d])continue;
  rough[d]=none_of(hits[d].begin(),hits[d].end(),[&](int p){return p<=d;});
  L1[d]=none_of(hits[d].begin(),hits[d].end(),[&](int p){return seen[p];});
  int prev=0,prevP=0,deep=0,deepP=0,deepR=0;
  for(int p:hits[d]){
   if(owner[p]&&(!prev||rank[owner[p]]<rank[prev])){prev=owner[p];prevP=p;}
   if(maxRejectRank[p]>deep){deep=maxRejectRank[p];deepP=p;deepR=maxRejectRow[p];}
  }
  chosen[d]=!prev;
  if(chosen[d]){
   ++C.selected;rank[d]=1+deep;
   C.maxrank=max(C.maxrank,rank[d]);
   if(deep){
    outPrime[d]=deepP;via[d]=deepR;link[d]=blockOwner[deepR];
    ck(link[d]>0&&rank[link[d]]==deep);
   }
   for(int p:hits[d])owner[p]=d;
  }else{
   rank[d]=rank[prev];blockOwner[d]=prev;blockPrime[d]=prevP;
   for(int p:hits[d])if(rank[d]>maxRejectRank[p]){
    maxRejectRank[p]=rank[d];maxRejectRow[p]=d;
   }
  }
  for(int p:hits[d])seen[p]=1;
  ck(!rough[d]||L1[d]);ck(!L1[d]||chosen[d]);
  if(anchorPrime)ck(L1[d]==rough[d]);
  if(L1[d]&&!rough[d]){
   ++C.properFirst;
   for(int p:hits[d])if(p<=d){
    ck(p<d);
    u64 s=gcd(n,u64(d-p));ck(s>1&&gcd(s,u64(p))==1);
   }
  }
  // A missed selected row at depth k and any unresolved rejected row
  // at depth k have the same necessary quadratic lower cutoff.
  int k=rank[d]-1;
  ck(2ULL*d>=2+8ULL*k+u64(k)*(k? k-1:0));
  if(n%2==0)ck(u64(d)>=1+4ULL*q*k+2ULL*k*(k? k-1:0));
  if(chosen[d]&&k){
   ++C.chains;
   vector<int> labels;
   u64 sum=0;
   int v=d;
   while(link[v]){
    int a=link[v],r=via[v],p=outPrime[v],s=blockPrime[r];
    ck(0<a&&a<r&&r<v&&chosen[a]&&!chosen[r]);
    ck(prime(p)&&prime(s)&&p!=s);
    ck((n-v)%p==0&&(n-r)%p==0&&(n-r)%s==0&&(n-a)%s==0);
    ck((n-r)%(u64(p)*s)==0);
    ck(v-r>=p&&r-a>=s);
    ck(find(labels.begin(),labels.end(),p)==labels.end());
    labels.push_back(p);sum+=p;
    if(n%2==0)ck(p>=q&&s>=q&&p%2&&s%2&&v-r>=2*p&&r-a>=2*s);
    v=a;
   }
   ck(int(labels.size())==k);C.labels+=labels.size();
   ck(1+2ULL*k+sum<=u64(d));
   if(n%2==0)ck(1+2ULL*q*k+2*sum<=u64(d));
  }
 }
 if(n<=5000){
  vector<int> acc;
  for(int d=1;d<=D;++d){
   bool ok=gcd(n,n-d)==1;
   for(int a:acc)if(gcd(n-d,n-a)>1){ok=false;break;}
   ck(ok==bool(chosen[d]));if(ok)acc.push_back(d);
   bool first=gcd(n,n-d)==1;
   for(int a=1;a<d&&first;++a)if(candidate[a]&&gcd(n-d,n-a)>1)first=false;
   ck(first==bool(L1[d]));
  }
 }
 if(verbose)cout<<"Y="<<Y<<" n="<<n<<" D="<<D<<" selected="<<C.selected
  <<" proper-first="<<C.properFirst<<" chains="<<C.chains<<" labels="<<C.labels
  <<" maxrank="<<C.maxrank<<"\n";
 return C;
}
int main(){
 Counts total;
 for(u64 n=2;n<=5000;++n){
  auto c=run(n,0,false);total.selected+=c.selected;total.properFirst+=c.properFirst;
  total.chains+=c.chains;total.labels+=c.labels;total.primeAnchors+=c.primeAnchors;
  total.maxrank=max(total.maxrank,c.maxrank);
 }
 cout<<"4999 anchors; prime anchors="<<total.primeAnchors<<" selected="<<total.selected
 <<" proper-first="<<total.properFirst<<" chains="<<total.chains<<" labels="<<total.labels
 <<" maxrank="<<total.maxrank<<"\n";
 u64 n=1;for(int p:{2,3,5,7,11,13,17,19,23,29,31,37}){n*=p;if(p>=5)run(n,p,true);}
 cout<<"PASS\n";
}
