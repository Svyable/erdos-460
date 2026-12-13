function prime(x){if(x>=2n**64n)throw Error('primality test needs uint64');if(x<2n)return false;for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){if(x===p)return true;if(x%p===0n)return false}
let d=x-1n,s=0;while(d%2n===0n){d/=2n;s++}
function mp(a,k){let y=1n;while(k>0n){if(k%2n===1n)y=y*a%x;a=a*a%x;k/=2n}return y}
for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){if(a%x===0n)continue;let y=mp(a%x,d);if(y===1n||y===x-1n)continue;let pass=false;for(let i=1;i<s;i++){y=y*y%x;if(y===x-1n){pass=true;break}}if(!pass)return false}return true}
const ranges=(a,b)=>Array.from({length:b-a+1},(_,i)=>a+i);
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
const mod=(x,m)=>(x%m+m)%m;
function crt(a,m,b,n){for(let i=0n;i<n;i++)if((a+i*m)%n===mod(b,n))return a+i*m;throw Error('incompatible')}
let rows=[];
for(const kRaw of [3,4,5,8,12]){
 const K=BigInt(kRaw), sm=ranges(2,kRaw+1).map(BigInt).filter(prime);
 const t=ranges(5*kRaw+1,10*kRaw).map(BigInt).find(prime);
 const ks=ranges(kRaw+1,4*kRaw-1).map(BigInt).filter(k=>prime(k+1n)).slice(0,Math.min(4,Math.floor(kRaw/2)));
 let Q=sm.reduce((x,y)=>x*y,1n);
 let p=Q*t*2n+1n;while(!prime(p))p+=2n;
 const br=crt(p%Q,Q,2n*p,t);
 const qa=crt(Q-1n,Q,-2n,t);
 Q*=t;
 let b=(K*p/Q)*Q+br;while(b<K*p)b+=Q;if(b%p===0n)b+=Q;
 if(!(K*p<=b&&b<(K+1n)*p&&b%p!==0n))throw Error('bad b');
 const D=(5n*K+1n)*p;
 let q=(D/Q+1n)*Q+qa, steps=0;
 while(!prime(q)||ks.some(k=>!prime(q-k))){q+=Q;++steps;if(steps>1000000)throw Error('no q')}
 const n=b+p*q, ds=ks.map(k=>b+k*p);
 if(n%Q!==0n||n%p===0n||ds.some(d=>d<=BigInt(n.toString(2).length)**2n||d>=p*p||d>b**4n))throw Error('bad endpoint');
 for(let k=1n;k<=K;k++){const x=n-(b-k*p);if(gcd(n,x)===1n)throw Error('early hit')}
 if(gcd(n,n-b)!==1n||ds.some((d,i)=>gcd(n-b,n-d)!==p||q-ks[i]<=d))throw Error('late hit');
 let w=[0n,1n];for(const d of ds){const x=w[0]*d+b*w[1],y=w[1]*d,g=gcd(x,y);w=[x/g,y/g]}
 const powerBands=ds.map(d=>{let L=2n,j=0;while(d>=L**4n){++j;L=L**4n}return j});
 if(powerBands.some(j=>j!==powerBands[0]))throw Error('mixed bands');
 if(K===8n && 2n*w[0]<=3n*w[1])throw Error('multiplier lower bound');
 rows.push({K,p,b,q,n,D,t,ks,ds,steps,powerBands,w,ratio:Number(w[0])/Number(w[1])});
}
console.log(JSON.stringify(rows,(_,x)=>typeof x==='bigint'?x.toString():x,2));