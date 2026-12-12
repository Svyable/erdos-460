// Exact independent deadline envelopes, compared to actual greedy.
// c++ -O3 -std=c++17 research/deadline-envelope.cpp -o /tmp/deadline
// /tmp/deadline 41
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr U unit=1000000000000ULL;
void check(bool h,const char*msg){if(!h)throw runtime_error(msg);}
struct Interval{
 U lo=0,hi=0;
 void add(U a){lo+=unit/a;hi+=(unit+a-1)/a;}
};
struct Hit{unsigned p,next;};
void run(unsigned y,U n){
 unsigned D=sqrt((long double)(n-1));
 while(U(D+1)*(D+1)<n)++D;
 while(U(D)*D>=n)--D;
 if(y<7)return;
 const unsigned L=1u<<19,z=D/2;
 vector<bool> comp(z+1),actual(z+1),seen(z+1),due(z+1);
 vector<vector<Hit>> events(D/L+1);
 for(unsigned p=2;p<=z;++p)if(!comp[p]){
   if(U(p)*p<=z)for(unsigned j=p*p;j<=z;j+=p)comp[j]=true;
   if(p<=y)continue;
   unsigned a=n%p;
   check(a!=0,"unexpected anchor prime");
   if(!(a&1))a+=p;
   if(a+2*p<=D)events[a/L].push_back({p,a});
 }
 vector<unsigned> head(L);
 vector<U> direct{n};
 Interval lower,mass,upper,missing,ambig;
 U nlow=0,nsel=0,nupp=0,nambig=0;
 for(unsigned base=0;base<=D;base+=L){
   unsigned end=min(base+L,D+1);
   fill(head.begin(),head.end(),0);
   vector<Hit> links(1);
   for(auto h:events[base/L]){
     unsigned a=h.next;
     for(;a<end;a+=2*h.p){
       unsigned &i=head[a-base];
       links.push_back({h.p,i});i=links.size()-1;
     }
     if(a<=D)events[a/L].push_back({h.p,a});
   }
   vector<Hit>().swap(events[base/L]);
   for(unsigned a=base+1;a<end;a+=2){
     if(gcd(U(a),n)!=1)continue;
     unsigned cnt=0,single=0;
     bool blocked=false,certified=false;
     for(unsigned i=head[a-base];i;i=links[i].next){
       unsigned p=links[i].p;
       if(seen[p]){++cnt;single=p;}
       blocked|=actual[p]; certified|=due[p];
     }
     bool force=cnt==0,keep=!certified;
     check(!force||!blocked,"unsound lower envelope");
     check(!blocked?keep:true,"unsound upper envelope");
     if(y<=19){
       bool ok=true;
       for(U m:direct)if(gcd(n-a,m)!=1){ok=false;break;}
       check(ok==!blocked,"independent gcd scan mismatch");
       if(ok)direct.push_back(n-a);
     }
     // Lower and upper envelopes depend only on seen and due, never actual.
     if(a>y){
       if(force){lower.add(a);++nlow;}
       if(!blocked){mass.add(a);++nsel;}
       if(keep){upper.add(a);++nupp;}
       if(!blocked&&!force)missing.add(a);
       if(keep&&blocked){ambig.add(a);++nambig;}
     }
     if(cnt==1)due[single]=true;
     for(unsigned i=head[a-base];i;i=links[i].next){
       unsigned p=links[i].p;
       seen[p]=true;
       if(force)due[p]=true;
       if(!blocked)actual[p]=true;
       check(!due[p]||actual[p],"deadline false");
     }
   }
 }
 cout<<y<<','<<D<<','<<nlow<<','<<nsel<<','<<nupp<<','<<nambig;
 for(auto v:{lower,mass,upper,missing,ambig})cout<<','<<v.lo<<','<<v.hi;
 cout<<endl;
}
int main(int argc,char**argv){
 unsigned maxY=argc>1?stoul(argv[1]):41;
 check(maxY<=43,"memory/cutoff limit");
 cout<<"Y,D,forced,selected,upper,unresolved_rejected,Llo,Lhi,Wlo,Whi,Ulo,Uhi,missLo,missHi,ambigLo,ambigHi"<<endl;
 U n=1;
 for(unsigned y:{2,3,5,7,11,13,17,19,23,29,31,37,41,43}){if(y>maxY)break;n*=y;run(y,n);}
}
