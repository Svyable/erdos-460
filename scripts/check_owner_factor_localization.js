// Exact integer finite regression; no asymptotic or Lean claim.
function checkOwnerFactorLocalization(N=512) {
  const factors=Array.from({length:N+1},()=>[]);
  for(let p=2;p<=N;p++) if(!factors[p].length) for(let m=p;m<=N;m+=p) factors[m].push(p);
  const pi=Array(N+1).fill(0); for(let m=1;m<=N;m++) pi[m]=pi[m-1]+Number(factors[m].length===1&&factors[m][0]===m);
  const assert=(v,msg)=>{if(!v)throw Error(msg)};
  const scale=1n<<40n;
  let cases=0, binTests=0, smallTests=0, pairs=0, hits=0, farOnly=0, mixed=0;
  for(let n=3;n<=N;n++) for(const zero of [false,true]){
    const owner=new Map(), S=[];
    if(zero) for(const p of factors[n])owner.set(p,0);
    for(let a=1;a<n;a++) if(factors[n-a].every(p=>!owner.has(p))){
      S.push(a);for(const p of factors[n-a])owner.set(p,a);
    }
    const selected=new Set(S);
    for(let X=1;X<n;X*=2){
      const B=S.filter(a=>X<=a&&a<2*X);
      for(const Y of [Math.floor(X/4),Math.floor(X/2),X]){
        assert(B.filter(a=>factors[n-a].length&&factors[n-a][0]<=Y).length<=pi[Y],"small-factor owner injection");smallTests++;
      }
    }
    for(const Q of [2,4,8]){
      const bins=new Map();
      for(const [p,a] of owner){
        if(a===0||p<=Q*factors[n-a][0])continue;
        let P=1;while(2*P<=p)P*=2;
        if(!bins.has(P))bins.set(P,[]);
        bins.get(P).push([p,a]);pairs++;
      }
      for(const [P,edges] of bins){
        const rmax=Math.floor((2*P-1)/Q);
        const A=new Set(edges.map(e=>e[1]));
        let k=0,t=1;while(t*P<=n){t*=P;k++}
        assert(A.size<=pi[rmax],"far-factor owner count");
        assert(edges.length<=pi[rmax]*k,"far-factor pair count");
        for(const a of A)assert(edges.filter(e=>e[1]===a).length<=k,"height multiplicity");
        binTests++;
      }
      const L=8;
      let cap=0n,actual=0n;
      for(const edges of bins.values())for(const [p,a] of edges){
        for(let d=a+p;d<n&&d<p*p*p;d+=p)if(d>=L)cap+=scale/BigInt(d);
      }
      for(let d=L;d<n;d++){
        if(selected.has(d)||factors[n-d].some(p=>p*p*p<=d))continue;
        const B=factors[n-d].filter(p=>owner.get(p)<d);
        assert(B.length>0,"greedy witness");
        const isFar=p=>owner.get(p)>0&&p>Q*factors[n-owner.get(p)][0];
        if(B.some(isFar))hits++;
        if(B.every(isFar)){actual+=scale/BigInt(d);farOnly++}
        if(B.some(isFar)&&B.some(p=>!isFar(p)))mixed++;
      }
      assert(actual<=cap,"far-only rounded mass exceeds raw capacity");
    }
    cases++;
  }
  return {cases,binTests,smallTests,pairs,hits,farOnly,mixed};
}
console.log(JSON.stringify(checkOwnerFactorLocalization()));
