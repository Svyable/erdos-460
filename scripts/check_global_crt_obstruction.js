// Finite local-height relaxation and exact CRT diagnostics, not a counterexample to #460.
function checkCRTBarrier(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const N=8192,f=Array.from({length:N+1},()=>[]),primes=[];
 for(let p=2;p<=N;p++)if(!f[p].length){primes.push(p);for(let m=p;m<=N;m+=p)f[m].push(p)}
 const mod=(x,p)=>((x%p)+p)%p;
 const inv=(a,p)=>{let t=0n,u=1n,r=p,s=mod(a,p);while(s){const q=r/s;[r,s]=[s,r-q*s];[t,u]=[u,t-q*u]}assert(r===1n,"CRT coprime");return mod(t,p)};
 function crt(rows){let r=0n,M=1n;for(const [p0,a0] of rows){const p=BigInt(p0),a=BigInt(a0);r+=M*mod((a-r)*inv(M,p),p);M*=p;assert(0n<=r&&r<M,"CRT canonical residue")}assert(rows.every(([p,a])=>r%BigInt(p)===BigInt(a)%BigInt(p)),"CRT simultaneous congruences");return [r,M]}
 let synthetic=0,groups=0,labels=0,supports=0,syntheticAbove=0;
 const examples=[];
 for(const h of [64,128,256,512,1024]) {
   const nominal=1n<<BigInt(h),rows=[],used=new Set(),offs=new Set();
   for(let b=5;b<=11;b++){
     const P=2**b,J=Math.floor(h/(2*(b+1))); if(J<1)continue;
     const ps=primes.filter(p=>P<=p&&p<2*P);
     for(let i=0;i<Math.floor(ps.length/J);i++){
       const a=P+i,group=ps.slice(i*J,(i+1)*J);let product=1n;
       assert(!offs.has(a),"distinct owner");offs.add(a);
       for(const p of group){
         assert(!used.has(p),"distinct label");used.add(p);product*=BigInt(p);
         assert(a<=2*p&&p<=2*a,"comparable owner");
         let X=1;while(X<4*p)X*=2;
         assert(a+p<2*X&&BigInt(X)**9n<BigInt(p)**20n,"activation support");
         assert(BigInt(2*X)<nominal,"complete target block");supports++;
         rows.push([p,a]);labels++;
       }
       assert(product<=nominal-BigInt(a),"individual height");groups++;
     }
   }
   const [r,M]=crt(rows);
   if(r>nominal)syntheticAbove++;
   examples.push({heightBits:h,labels:rows.length,modulusBits:M.toString(2).length,residueBits:r.toString(2).length,realizesNominal:r===nominal%M});synthetic++;
 }
 let actual=0,actualLabels=0,compressed=0;
 for(let n=3;n<=512;n++)for(const zero of [false,true]){
   const own=new Map();
   if(zero)for(const p of f[n])own.set(p,0);
   for(let a=1;a<n;a++)if(f[n-a].every(p=>!own.has(p)))for(const p of f[n-a])own.set(p,a);
   const rows=[...own].filter(([p,a])=>a>0&&p>=8&&p<=8*a&&a+p<n);
   const [r,M]=crt(rows);
   assert(r===BigInt(n)%M,"actual residue");
   if(M>BigInt(n)){assert(r===BigInt(n),"compressed exact representative");compressed++}
   actual++;actualLabels+=rows.length;
 }
 return {synthetic,groups,labels,supports,syntheticAbove,examples,actual,actualLabels,compressed};
}
console.log(JSON.stringify(checkCRTBarrier()));
