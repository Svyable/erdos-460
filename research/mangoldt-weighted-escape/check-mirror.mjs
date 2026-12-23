// Integer-only independent replay of Mangoldt incidence and hyperbola fold.
// Usage: node check-mirror.mjs [limit]; default 5000.
const lim = Number(globalThis.process?.argv?.[2] ?? 5000);
if (!Number.isSafeInteger(lim) || lim < 2 || lim > 100000) throw Error("bad limit");
const spf = new Uint32Array(lim+1);
for (let p=2;p<=lim;p++) if (!spf[p]) {
  for (let m=p;m<=lim;m+=p) if (!spf[m]) spf[m]=p;
}
const base=new Uint32Array(lim+1);
for(let d=2;d<=lim;d++){
  let t=d,p=spf[d]; while(t%p===0)t/=p;
  if(t===1)base[d]=p;
}
let marks=0,inc=0,fold=0,nonfixed=0,fixed=0,unit=0;
function check(x,label){if(!x)throw Error(label)}
for(let n=2;n<=lim;n++){
  const direct=Array(n).fill(1n), mirror=Array(n).fill(1n);
  function eligible(d){const a=n%d;return a>0 && spf[n-a]>a}
  for(let d=2;d<n;d++){
    if(!eligible(d))continue;
    let a=n%d,m=n-a,q=Math.floor(n/d);
    check(d*q===m && a<d,"incidence");
    if(base[d]){direct[m]*=BigInt(base[d]);inc++}
    if(q===1){unit++;if(base[d])mirror[m]*=BigInt(base[d]);continue}
    check(eligible(q)&&n%q===a&&Math.floor(n/q)===d,"mirror");
    if(d>q)continue;
    if(d===q)fixed++;else nonfixed++;
    if(base[d])mirror[m]*=BigInt(base[d]);
    if(d<q&&base[q])mirror[m]*=BigInt(base[q]);
    fold++;
  }
  for(let m=2;m<n;m++){
    const want=spf[m]>n-m?BigInt(m):1n;
    if(want!==1n)marks++;
    check(direct[m]===want,"direct product");
    check(mirror[m]===want,"mirror product");
  }
}
check(15%2===1&&(15-1)%2===0&&(15-3)%2===0,"nonrough repeated-label control");
check(2-1===1&&base[1]===0,"unit control");
console.log(JSON.stringify({lim,marks,inc,fold,nonfixed,fixed,unit,verdict:"PASS"}));
