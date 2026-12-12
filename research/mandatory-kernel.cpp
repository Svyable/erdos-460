// Exact witness-cover kernel. g++ -O3 -std=c++17 research/mandatory-kernel.cpp -o /tmp/kernel
// /tmp/kernel 41 ; default through Y=37. No floating arithmetic in reported weight bounds.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <map>
#include <stdexcept>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr U unit=1000000000000ULL;
void check(bool b,const char* msg){if(!b)throw runtime_error(msg);}
struct Interval{
 U lo=0,hi=0;
 void add(U a){lo+=unit/a;hi+=(unit+a-1)/a;}
};
struct Hit{unsigned p,next;};
void run(unsigned y,U n){
 unsigned D=sqrt((long double)(n-1));
 while(U(D+1)*(D+1)<n)++D;
 while(U(D)*D>=n)--D;
 if(y<13)return;
 // For p>Y>=13, p>=17, log2 log2 p>2; 17^16>D
 // for these explicitly supported endpoints. Thus the time-of-use test is automatic.
 check(D<1000000000,"finite qualification bound");
 const unsigned L=1u<<19,z=D/2;
 vector<bool> comp(z+1),mandatory(z+1),chosen(z+1),all(z+1);
 vector<unsigned> owner(z+1);
 vector<vector<Hit>> events(D/L+1);
 for(unsigned p=2;p<=z;++p)if(!comp[p]){
   if(U(p)*p<=z)for(unsigned j=p*p;j<=z;j+=p)comp[j]=true;
   if(p<=y)continue;
   unsigned a=n%p;
   check(a!=0,"unexpected anchor prime");
   if(!(a&1))a+=p;
   if(a+2*p<=D)events[a/L].push_back({p,a});
 }
 vector<unsigned> head(L),used;
 // Store only clauses of >=2 blockers; singleton constraints are mandatory.
 vector<unsigned> flat;
 vector<unsigned> ends;
 vector<U> direct{n};
 U rejected=0,free=0,single=0,nontrivial=0;
 Interval weight;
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
     used.clear();
     for(unsigned i=head[a-base];i;i=links[i].next)if(owner[links[i].p])used.push_back(links[i].p);
     if(y<=23){
       bool ok=true;
       for(U m:direct)if(gcd(n-a,m)!=1){ok=false;break;}
       check(ok==used.empty(),"independent gcd scan mismatch");
       if(ok)direct.push_back(n-a);
     }
     if(used.empty()){
       for(unsigned i=head[a-base];i;i=links[i].next)owner[links[i].p]=a;
       if(a>1)weight.add(a);
       continue;
     }
     ++rejected;
     bool isfree=false;
     for(unsigned p:used)if(owner[p]==1 || U(p)>U(owner[p])*y*y){isfree=true;break;}
     if(isfree){++free;continue;}
     ++nontrivial;
     for(unsigned p:used)all[p]=true;
     if(used.size()==1){mandatory[used[0]]=true;++single;}
     else{
       flat.insert(flat.end(),used.begin(),used.end());
       check(flat.size()<UINT32_MAX,"clause storage overflow");
       ends.push_back(flat.size());
     }
   }
 }
 Interval fm,am,extra;
 U nf=0,na=0,nres=0,nextra=0;
 for(unsigned p=2;p<=z;++p){
   if(mandatory[p]){chosen[p]=true;fm.add(p);++nf;}
   if(all[p]){am.add(p);++na;}
 }
 unsigned start=0;
 // Mandatory first; then choose maximum p in uncovered clauses.
 // This produces a valid cover, not necessarily optimum if any residual survives.
 for(unsigned end:ends){
   bool covered=false;
   unsigned best=0;
   for(unsigned i=start;i<end;++i){unsigned p=flat[i];covered|=mandatory[p];best=max(best,p);}
   if(!covered){
     ++nres;
     bool already=false;
     for(unsigned i=start;i<end;++i)already|=chosen[flat[i]];
     if(!already){chosen[best]=true;extra.add(best);++nextra;}
   }
   start=end;
 }
 start=0;
 for(unsigned end:ends){
   bool covered=false;
   for(unsigned i=start;i<end;++i)covered|=chosen[flat[i]];
   check(covered,"uncovered residual");
   start=end;
 }
 // Exact enclosure for excess at integer thresholds T=1,2,4.
 // Group mandatory/selected primes by actual positive owner.
 struct Load{U lo=0,hi=0;};
 map<unsigned,Load> lower,upper;
 for(unsigned p=2;p<=z;++p){
   if(mandatory[p]){lower[owner[p]].lo+=unit/p;lower[owner[p]].hi+=(unit+p-1)/p;}
   if(chosen[p]){upper[owner[p]].lo+=unit/p;upper[owner[p]].hi+=(unit+p-1)/p;}
 }
 cout<<y<<','<<D<<','<<rejected<<','<<free<<','<<nontrivial<<','<<single<<','<<nf<<','<<na<<','<<nres<<','<<nextra;
 for(auto v:{weight,fm,am,extra})cout<<','<<v.lo<<','<<v.hi;
 for(U T:{1,2,4}){
   U lo=0,hi=0;
   for(auto [a,v]:lower){
     U ceil=(T*unit+a-1)/a;
     if(v.lo>ceil)lo+=v.lo-ceil;
   }
   for(auto [a,v]:upper){
     U floor=T*unit/a;
     if(v.hi>floor)hi+=v.hi-floor;
   }
   cout<<','<<lo<<','<<hi;
 }
 cout<<endl;
}
int main(int argc,char**argv){
 unsigned maxY=argc>1?stoul(argv[1]):37;
 check(maxY<=41,"memory/cutoff limit");
 cout<<"Y,D,rejected,free,clauses,singletons,mandatory,all,residual,extra,Wlo,Whi,Flo,Fhi,Alo,Ahi,Elo,Ehi,X1lo,X1hi,X2lo,X2hi,X4lo,X4hi"<<endl;
 U n=1;
 for(unsigned y:{2,3,5,7,11,13,17,19,23,29,31,37,41}){if(y>maxY)break;n*=y;run(y,n);}
}
