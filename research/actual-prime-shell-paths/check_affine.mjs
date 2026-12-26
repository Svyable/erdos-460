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


// Whole-tail center lifts and exact prime-payment injections (not a
// numerical test of convergence). SPF infinity for the translate 1.
{
  let controls=0, paid=0;
  for(const [y,M] of [[3,6],[5,30],[7,210],[11,2310],[13,30030],[17,510510]]) {
    const spf=new Int32Array(M+y+1);
    for(let i=2;i<spf.length;i++) if(!spf[i])
      for(let j=i;j<spf.length;j+=i) if(!spf[j]) spf[j]=i;
    const min=m=>m===1?Infinity:spf[m];
    const rough=(n,a)=>a>0&&a<n&&min(n-a)>a;
    for(let c=2;c<y;c++) {
      for(let a=1;a<M+c;a++) {
        const u=a-c;
        const predicted=(a<c&&rough(c,a))||u===1||(u>y&&min(M-u)>a);
        if(rough(M+c,a)!==predicted) throw Error('whole-center split failure '+[M,c,a]);
        controls++;
      }
      for(let d=c+1;d<y;d++) {
        const pay=new Set(),globalPay=new Set();
        let paymentProduct=1n,endpointProduct=1n;
        for(let s=c+1;s<=d;s++) endpointProduct*=BigInt(M+s);
        for(let u=y+1;u<M;u++) {
          const low=rough(M+c,u+c),high=rough(M+d,u+d);
          if(high&&!low) throw Error('tail monotonicity failure');
          if(low&&!high) {
            const p=min(M-u),s=p-u;
            if(!(c<s&&s<=d&&p>y&&(M+s)%p===0&&p===spf[p]))
              throw Error('invalid loss payment '+[M,c,d,u,p,s]);
            const key=s+','+p;
            if(pay.has(key)) throw Error('duplicate payment');
            pay.add(key);
            if(globalPay.has(p)||p>2*(u+c)) throw Error('global payment injection or weight');
            globalPay.add(p); paymentProduct*=BigInt(p);
            paid++;
          }
        }
        if(endpointProduct%paymentProduct!==0n) throw Error('global payment product');
      }
    }
  }
  process.stdout.write('Whole-center split controls '+controls+', distinct endpoint-prime payments '+paid+'\n');
}
