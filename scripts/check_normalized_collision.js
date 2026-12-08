// Exact integer-floor surrogate for normalized scale algebra; not a sieve theorem.
function checkNormalized(){
 const bitlen=x=>x.toString(2).length, SCALE=1n<<60n;
 const assert=(b,m)=>{if(!b)throw Error(m)};
 let cases=0,terms=0,max=0n,maxB=0;
 for(let b=3;b<=4096;b++){
  // p in [2^b,2^(b+1)); all admissible blocks satisfy b<=j< (5/2)(b+1)
  let s=0n;
  for(let j=b;j<Math.ceil(5*(b+1)/2);j++){
   s+=SCALE/BigInt((1+j-b)*bitlen(j));terms++;
  }
  assert(s<=3n*SCALE,"uniform normalized kernel");
  if(s>max){max=s;maxB=b}
  cases++;
 }
 const N=512,f=Array.from({length:N+1},()=>[]);
 for(let p=2;p<=N;p++)if(!f[p].length)for(let m=p;m<=N;m+=p)f[m].push(p);
 let inputs=0,owners=0,primes=0,blocks=0,regular=0,exceptional=0;
 for(let n=3;n<=N;n++)for(const zero of [false,true]){
  const own=new Map(), S=[];
  if(zero)for(const p of f[n])own.set(p,0);
  for(let a=1;a<n;a++)if(f[n-a].every(p=>!own.has(p))){
   S.push(a);for(const p of f[n-a])own.set(p,a)
  }
  let total=0n,byOwner=new Map(),byPrime=new Map();
  for(const [p,a] of own){
   if(p<8||a===0)continue;
   const b=bitlen(p)-1;
   let c=0n;
   for(let X=8,j=3;2*X<=n;X*=2,j++){
    if(p>=2*X||p**5<=X**2||a>=2*X)continue;
    const term=SCALE/(BigInt(p)*BigInt(Math.max(1,1+j-b))*BigInt(bitlen(j)));
    c+=term;blocks++;
   }
   assert(c<=3n*SCALE/BigInt(p),"prime scaled capacity");
   byPrime.set(p,c);total+=c;byOwner.set(a,(byOwner.get(a)||0n)+c);primes++;
  }
  let reg=0n,exc=0n;
  for(const a of S){
   const c=byOwner.get(a)||0n;
   assert(c===f[n-a].reduce((v,p)=>v+(byPrime.get(p)||0n),0n),"owner regrouping");
   // integer test of M(a) <= 2 using a common denominator product
   const ps=f[n-a].filter(p=>p>=8),den=ps.reduce((v,p)=>v*BigInt(p),1n);
   const num=ps.reduce((v,p)=>v+BigInt(a)*den/BigInt(p),0n);
   if(num<=2n*den){reg+=c;regular++;assert(c<=6n*SCALE/BigInt(a),"regular owner bound")}
   else{exc+=c;exceptional++}
   owners++;
  }
  assert(reg+exc===total,"budget conservation");inputs++;
 }
 return {kernelCases:cases,kernelTerms:terms,maxScaledKernel:Number(max)/Number(SCALE),maxB,inputs,owners,primes,blocks,regular,exceptional};
}
console.log(JSON.stringify(checkNormalized()));
