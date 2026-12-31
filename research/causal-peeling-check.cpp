#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <climits>
#include <vector>
using namespace std;
using u64=uint64_t;
static void ck(bool b){if(!b)throw runtime_error("check failed");}
static const u64 S=1000000000000ULL;
struct Stats{u64 count=0,lo=0,hi=0;};
static Stats stats(const vector<uint8_t>& v,int Y){Stats r;for(int d=max(1,Y+1);d<(int)v.size();d++)if(v[d]){++r.count;r.lo+=S/d;r.hi+=(S+d-1)/d;}return r;}
static void run(u64 n,int Y,bool verbose){
 int D=sqrtl(n-1);while((u64)(D+1)*(D+1)<n)++D;while((u64)D*D>=n)--D;
 vector<uint8_t> isprime(D+1,1),C(D+1),G(D+1),R(D+1),L(D+1),U(D+1),seen(D+1);
 vector<vector<int>> hits(D+1);
 vector<int> rank(D+1), ownerRank(D+1), rejectionRank(D+1);
 for(int p=2;p<=D;p++)if(isprime[p]){if((u64)p*p<=(u64)D)for(int x=p*p;x<=D;x+=p)isprime[x]=0; if(n%p)for(int d=n%p;d<=D;d+=p)hits[d].push_back(p);}
 for(int d=1;d<=D;d++)C[d]=gcd(n,(u64)d)==1;
 for(int d=1;d<=D;d++)if(C[d]){
  // Independent chronological rank recurrence: selected vertices use
  // one plus the largest earlier rejection rank; rejected vertices use
  // the least rank of their earlier selected blockers.
  int earliest=INT_MAX, deepest=0;
  for(int p:hits[d]){if(ownerRank[p])earliest=min(earliest,ownerRank[p]);deepest=max(deepest,rejectionRank[p]);}
  G[d]=earliest==INT_MAX;
  if(G[d]){rank[d]=1+deepest;for(int p:hits[d])ownerRank[p]=rank[d];}
  else{rank[d]=earliest;for(int p:hits[d])rejectionRank[p]=max(rejectionRank[p],rank[d]);}
  R[d]=none_of(hits[d].begin(),hits[d].end(),[&](int p){return p<=d;});
 }
 if(n<=10000){vector<int> acc;for(int d=1;d<=D;d++){bool ok=gcd(n,n-d)==1;for(int a:acc)if(gcd(n-d,n-a)>1){ok=false;break;}ck(ok==G[d]);if(ok)acc.push_back(d);}}
 auto step=[&](const vector<uint8_t>& T){vector<uint8_t> out(D+1);fill(seen.begin(),seen.end(),0);for(int d=1;d<=D;d++)if(C[d]){out[d]=none_of(hits[d].begin(),hits[d].end(),[&](int p){return seen[p];});if(T[d])for(int p:hits[d])seen[p]=1;}return out;};
 auto print=[&](const char* label,const vector<uint8_t>& v){auto s=stats(v,Y);if(verbose)cout<<label<<":"<<s.count<<","<<s.lo<<","<<s.hi<<" ";};
 U=C;if(verbose)cout<<"n="<<n<<" Y="<<Y<<" D="<<D<<" ";print("rough",R);print("greedy",G);
 int q=2; if(n%2==0){for(; ;q++){bool prime=true;for(int p=2;p<=q/p;p++)if(q%p==0){prime=false;break;}if(prime&&n%q!=0)break;}}
 int maxround=0;for(int k=1;k<=D+1;k++){auto l=step(U);auto u=step(l);for(int d=1;d<=D;d++){ck(!L[d]||l[d]);ck(!u[d]||U[d]);ck(!l[d]||G[d]);ck(!G[d]||u[d]);if(k==1)ck(!R[d]||l[d]);ck(l[d]==(C[d]&&G[d]&&rank[d]<=k));ck(u[d]==(C[d]&&(G[d]||rank[d]>k)));if(n%2==0&&(u64)d<1+4ULL*q*k){ck(l[d]==G[d]);ck(u[d]==G[d]);}}L.swap(l);U.swap(u);maxround=k;if(k<=8){string a="L"+to_string(k);print(a.c_str(),L);}if(L==U)break;}
 ck(L==G&&U==G);if(verbose)cout<<"rounds="<<maxround<<"\n";
}
int main(){for(u64 n=2;n<=5000;n++)run(n,0,false);cout<<"4999 consecutive anchors passed\n";u64 n=1;for(int p:{2,3,5,7,11,13,17,19,23,29,31,37}){n*=p;if(p>=5)run(n,p,true);}run(26,0,true);run(73,0,true);}
