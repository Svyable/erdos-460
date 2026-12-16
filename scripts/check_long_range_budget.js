// Finite integer checks only, not analytic sieve verification.
function checkLongRangeBudget(N=1024){
  const cases=[...Array.from({length:N-2},(_,i)=>i+3),2048,4096,8192];
  const M=Math.max(...cases),f=Array.from({length:M+1},()=>[]);
  for(let p=2;p<=M;p++)if(!f[p].length)for(let m=p;m<=M;m+=p)f[m].push(p);
  const SCL=1n<<40n,assert=(ok,msg)=>{if(!ok)throw Error(msg)};
  let inputs=0,blocks=0,rough=0,large=0,short=0,regular=0,exceptional=0,e1=0,e2=0,e3=0,richOwners=0,shortPairs=0,spacingTests=0;
  let massShort=0n,massRegular=0n,massExceptional=0n;
  // Fixed small thresholds deliberately exercise the exceptional classes.
  // theta=2/5, kappa=9/20, delta=1/4, C=2, J=1; H=floor(X/2).
  // BigInt powers avoid rounding at exponent boundaries.
  for(const n of cases)for(const zero of [false,true]){
    const owner=new Map(),S=new Set();
    if(zero)for(const p of f[n])owner.set(p,0);
    for(let a=1;a<n;a++)if(f[n-a].every(p=>!owner.has(p))){
      S.add(a);for(const p of f[n-a])owner.set(p,a);
    }
    const J=1,C=2,rich=new Set();
    for(const a of S){
      const ps=f[n-a].filter(q=>q>1&&a<=C*q);
      if(ps.length>J){
        rich.add(a);richOwners++;
        let prod=1n;
        for(const q of ps){prod*=BigInt(q);assert(a<=C*q,"comparable prime")}
        assert(BigInt(n-a)%prod===0n,"product height");
        assert(BigInt(a)**BigInt(J+1)<BigInt(n)*BigInt(C)**BigInt(J+1),"rich source height cutoff");
      }
    }
    for(let X=2;2*X<=n;X*=2){
      blocks++;
      const H=Math.floor(X/2),xx=BigInt(X), shortByP=new Map();
      let actualShort=0n;
      for(let d=X;d<2*X;d++){
        const ps=f[n-d];
        if(ps.some(p=>BigInt(p)**5n<=xx**2n))continue;
        rough++;
        if(S.has(d))continue;
        const witnesses=ps.filter(p=>owner.get(p)<d);
        assert(witnesses.length>0,"rejected rough hit must have witness");
        for(const p of witnesses)assert((d-owner.get(p))%p===0&&d-owner.get(p)>=p,"positive gap");
        const sh=witnesses.filter(p=>d-owner.get(p)<=H);
        if(sh.length){
          short++;actualShort+=SCL/BigInt(d);
          for(const p of sh){if(!shortByP.has(p))shortByP.set(p,[]);shortByP.get(p).push(d);shortPairs++}
        }
        const largeW=witnesses.filter(p=>BigInt(p)**20n>xx**9n);
        if(!largeW.length)continue;
        large++;
        // Remove zero and small-gap witnesses at the TARGET level, as in the proof.
        if(sh.length||largeW.some(p=>owner.get(p)===0))continue;
        const E=largeW.map(p=>({p,a:owner.get(p),near:BigInt(p)**4n>xx**3n,late:owner.get(p)>C*p,rich:rich.has(owner.get(p))}));
        if(E.some(e=>!e.near&&!e.late&&!e.rich)){
          regular++;massRegular+=SCL/BigInt(d);
        }else{
          exceptional++;massExceptional+=SCL/BigInt(d);
          assert(E.every(e=>e.near||e.late||e.rich),"exception union");
          if(E.some(e=>e.near))e1++;
          if(E.some(e=>e.late))e2++;
          if(E.some(e=>e.rich))e3++;
        }
      }
      let cap=0n;
      for(const [p,ds] of shortByP){
        const a=owner.get(p);
        assert(a>0&&p<=H,"short gap implies positive owner");
        assert(ds.length<=Math.floor(H/p),"one positive multiple per p units");
        assert(ds.every(d=>a<d&&d<=a+H),"short interval");
        for(let i=1;i<ds.length;i++)assert(ds[i]-ds[i-1]>=p,"spacing");
        cap+=BigInt(Math.floor(H/p))*(SCL/BigInt(X));
        spacingTests++;
      }
      assert(actualShort<=cap,"deduplicated raw gap cap");
      massShort+=actualShort;
    }
    inputs++;
  }
  return {inputs,blocks,rough,large,short,shortPairs,spacingTests,regular,exceptional,e1,e2,e3,richOwners,
    roundedMassUnits:{short:massShort.toString(),regular:massRegular.toString(),exceptional:massExceptional.toString()}};
}
console.log(JSON.stringify(checkLongRangeBudget()));
