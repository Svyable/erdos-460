// Independent finite control only: the analytic tail theorem is not computed.
const ys=[3,5,7,11,13,17,19], ns=[]; let M=2;
for(const y of ys){M*=y;ns.push(M+2)}
const max=ns.at(-1), lp=new Uint32Array(max+1);
for(let p=2;p<=max;p++)if(lp[p]===0){lp[p]=p;if(p*p<=max)for(let q=p*p;q<=max;q+=p)if(lp[q]===0)lp[q]=p}
let checks=0;
for(let i=0;i<ns.length;i++){
 const n=ns[i],y=ys[i];
 let sum=0,count=0;
 for(let p=2;p<n;p++)if(lp[p]===p){
  const rough=n-p===1||lp[n-p]>p;
  if(p<=y && rough!==(p===3))throw Error('small prime profile');
  if(rough){sum+=1/p;count++}
  for(const m of [2,3,5]){
   const a=m*p+2;
   if(a<n && (n-2)%m===0 && (n-a===1||lp[n-a]>a))throw Error('centered fixed multiplier');
  }
  checks++;
 }
 console.log(y,n,count,sum.toFixed(9))
}
console.log('prime affine finite checks',checks);
