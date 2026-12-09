// Exact integer-floor test of a discrete activation-sensitive kernel; not an analytic sieve bound.
function checkActivation(){
 const SCALE=1n<<55n,bitlen=x=>x.toString(2).length;
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const end=b=>Math.ceil(20*(b+1)/9)-1; // kappa=9/20
 const cap=(p,b,j0)=>{
   const last=end(b); if(j0>last)return 0n;
   const ratio=Math.ceil((last-b+1)/(j0-b+1));
   return 2n*SCALE*BigInt(bitlen(ratio))/(BigInt(p)*BigInt(bitlen(b)));
 };
 let suffixes=0,terms=0,maxRatio=0,zeroSupports=0;
 for(let b=3;b<=2048;b++){
   const last=end(b);let s=0n;
   for(let j=last;j>=b;j--){
     s+=SCALE/BigInt((j-b+1)*bitlen(j));terms++;
     const bound=cap(1,b,j);
     assert(s<=bound,"attenuated suffix bound");
     maxRatio=Math.max(maxRatio,Number(s)/Number(bound));suffixes++;
   }
   assert(cap(1,b,last+1)===0n,"empty support");zeroSupports++;
 }
 const ns=[...Array.from({length:510},(_,i)=>i+3),1024,2048,4096];
 const N=Math.max(...ns),f=Array.from({length:N+1},()=>[]);
 for(let p=2;p<=N;p++)if(!f[p].length)for(let m=p;m<=N;m+=p)f[m].push(p);
 let inputs=0,primeBudgets=0,activeTerms=0,owners=0,regular=0,exceptional=0,roughHits=0,witnesses=0,eligibleWitnesses=0,discardedWitnesses=0,slabs=0;
 for(const n of ns)for(const zero of [false,true]){
   const own=new Map(),selected=new Set();
   if(zero)for(const p of f[n])own.set(p,0);
   for(let a=1;a<n;a++)if(f[n-a].every(p=>!own.has(p))){
     selected.add(a);for(const p of f[n-a])own.set(p,a);
   }
   const budgets=new Map(),caps=new Map(),active=new Map(),bySlab=new Map();
   for(const [p,a] of own){
     if(p<8||a===0||p>8*a)continue;
     const b=bitlen(p)-1,j0=Math.max(b,bitlen(a+p)-1);
     const rows=new Map();
     let total=0n;
     for(let j=3,X=8;2*X<=n;j++,X*=2){
       if(BigInt(p)**20n<=BigInt(X)**9n||a+p>=2*X)continue;
       assert(j>=j0&&j<=end(b),"activation support");
       const v=SCALE/(BigInt(p)*BigInt(j-b+1)*BigInt(bitlen(j)));
       rows.set(j,v);total+=v;activeTerms++;
     }
     if(!rows.size)continue;
     const c=cap(p,b,j0);assert(total<=c,"prime attenuated cap");
     active.set(p,rows);budgets.set(a,(budgets.get(a)||0n)+total);
     caps.set(a,(caps.get(a)||0n)+c);primeBudgets++;
   }
   const rich=new Set();
   let all=0n,reg=0n,exc=0n;
   for(const a of selected){
     const u=budgets.get(a)||0n,c=caps.get(a)||0n;
     assert(u<=c,"owner cap");
     all+=u;owners++;
     // Local bit-length proxy for log t(a), avoiding floating point.
     const g=BigInt(bitlen(bitlen(Math.max(2,a))));
     if(c*BigInt(a)<=SCALE*g){reg+=u;regular++}
     else{exc+=u;exceptional++;rich.add(a)}
   }
   for(const [p,rows] of active)for(const [j,v] of rows){
     const k=bitlen(j),row=bySlab.get(k)||[0n,0n];
     row[rich.has(own.get(p))?1:0]+=v;bySlab.set(k,row);
   }
   assert([...bySlab.values()].reduce((s,v)=>s+v[0],0n)===reg,"regular slab regrouping");
   assert([...bySlab.values()].reduce((s,v)=>s+v[1],0n)===exc,"exception slab regrouping");
   assert(reg+exc===all,"owner partition");slabs+=bySlab.size;
   for(let j=3,X=8;2*X<=n;j++,X*=2)for(let d=X;d<2*X;d++){
     if(selected.has(d)||f[n-d].some(p=>BigInt(p)**5n<=BigInt(X)**2n))continue;
     const ps=f[n-d].filter(p=>own.get(p)<d&&BigInt(p)**20n>BigInt(X)**9n);
     if(!ps.length)continue;roughHits++;
     for(const p of ps){
       const a=own.get(p);witnesses++;
       assert(d-a>=p&&(d-a)%p===0&&a+p<2*X,"exact witness support");
       if(p<8||a===0||p>8*a){discardedWitnesses++;continue}
       assert(active.has(p)&&active.get(p).has(j),"eligible witness missing from budget");
       eligibleWitnesses++;
     }
   }
   inputs++;
 }
 return {suffixes,kernelTerms:terms,zeroSupports,maxRatio,inputs,primeBudgets,activeTerms,owners,regular,exceptional,slabs,roughHits,witnesses,eligibleWitnesses,discardedWitnesses};
}
console.log(JSON.stringify(checkActivation()));
