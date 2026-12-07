// Finite integer regression of the acquisition-deficit cover lemma.
// Uses both initial conventions; no numerical test of sieve asymptotics.
function checkAcquisitionBand(N=1024) {
  const cases = [...Array.from({length:N-2},(_,i)=>i+3),2048,4096,8192];
  const M=Math.max(...cases);
  const factors=Array.from({length:M+1},()=>[]);
  const primes=[];
  for(let p=2;p<=M;p++)if(!factors[p].length){primes.push(p);for(let m=p;m<=M;m+=p)factors[m].push(p)}
  const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
  let inputs=0,blocks=0,rough=0,mediumInc=0,inactiveInc=0,activeInc=0,uncovered=0,large=0,selectedUncovered=0,positiveDeficits=0,improvedBlocks=0,gapInactiveInc=0,lateEntries=0;
  for(const n of cases)for(const zero of [false,true]){
    const owner=new Map(),S=new Set();
    if(zero)for(const p of factors[n])owner.set(p,0);
    for(let a=1;a<n;a++)if(factors[n-a].every(p=>!owner.has(p))){
      S.add(a);for(const p of factors[n-a])owner.set(p,a)
    }
    for(let X=2;2*X<=n;X*=2){
      let z=0;while((z+1)**5<=X*X)z++;
      const mid=p=>p>z&&p*p<=X;
      const active=p=>owner.get(p)+p<2*X;
      let R=0,all=0,miss=0,used=0,noMed=0,big=0,sel=0,oldUsed=0;
      for(const p of primes){if(p*p>X)break;if(mid(p)&&owner.get(p)>=p*p)lateEntries++}
      for(let d=X;d<2*X;d++){
        const ps=factors[n-d];if(ps.some(p=>p<=z))continue;
        R++;
        const m=ps.filter(mid);
        all+=m.length;miss+=m.filter(p=>!active(p)).length;used+=m.filter(active).length;
        oldUsed+=m.filter(p=>owner.get(p)<2*X).length;
        gapInactiveInc+=m.filter(p=>owner.get(p)<2*X&&!active(p)).length;
        if(m.some(active))continue;
        noMed++;
        if(S.has(d)){sel++;continue}
        const witnesses=ps.filter(p=>owner.get(p)<d);
        assert(witnesses.length>0,"greedy rejection without witness");
        assert(witnesses.every(p=>owner.get(p)+p<=d),"positive gap");
        assert(witnesses.every(p=>p*p>X),"inactive medium blocked a demand");
        big++;
      }
      assert(all===miss+used,"prime-band partition");
      assert(noMed===big+sel,"uncovered partition");
      assert(noMed>=R-used,"union bound");
      assert(noMed>=R-all+miss,"deficit lower bound");
      assert(oldUsed>=used,"gap-sensitive activation");
      if(R-used>0)positiveDeficits++;
      if(used<oldUsed)improvedBlocks++;
      blocks++;rough+=R;mediumInc+=all;inactiveInc+=miss;activeInc+=used;uncovered+=noMed;large+=big;selectedUncovered+=sel;
    }
    inputs++;
  }
  return {inputs,blocks,rough,mediumInc,inactiveInc,activeInc,uncovered,large,selectedUncovered,positiveDeficits,improvedBlocks,gapInactiveInc,lateEntries};
}
console.log(JSON.stringify(checkAcquisitionBand()));

// Constructed long-delay prefixes; exact BigInt gcd, no factoring enormous n.
function checkDelayedCRT(){
  const pairs=[[5,32],[7,64],[11,128],[11,256],[13,256],[13,512],[17,512],[17,1024]];
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
  let cases=0,missingHits=0,largeWitnessHits=0,coveredByOtherMedium=0;
  for(const [p,X] of pairs){
    const D=2*X-1,primes=[];
    for(let q=2;q<=D;q++)if(primes.every(r=>q%r!==0))primes.push(q);
    const P=BigInt(p);
    let M=1n;for(const q of primes)if(q!==p)M*=BigInt(q);
    let k=1n;while((1n+k*M)%P!==3n%P)k++;
    const n=1n+k*M;
    assert(n>BigInt(D),"prefix too long");
    let z=0;while((z+1)**5<=X*X)z++;
    assert(p>z&&p*p<=X,"CRT prime outside medium band");
    const small=primes.filter(q=>q<=z),medium=primes.filter(q=>q>z&&q*q<=X);
    for(const zero of [false,true]){
      const S=zero?[0]:[],owner=new Map();
      for(let a=zero?0:1;a<=D;a++){
        if(a>0){if(S.some(e=>gcd(n-BigInt(a),n-BigInt(e))!==1n))continue;S.push(a)}
        for(const q of medium)if((n-BigInt(a))%BigInt(q)===0n){
          assert(!owner.has(q),"duplicate owner");owner.set(q,a)
        }
      }
      assert(!owner.has(p),"CRT delay failed");
      const active=q=>owner.has(q)&&owner.get(q)+q<2*X;
      for(let d=X;d<2*X;d++){
        const m=n-BigInt(d);
        if(m%P!==0n||small.some(q=>m%BigInt(q)===0n))continue;
        missingHits++;
        if(medium.some(q=>active(q)&&m%BigInt(q)===0n)){coveredByOtherMedium++;continue}
        assert(!S.includes(d),"unacquired p hit selected");
        const gs=S.filter(a=>a<d).map(a=>gcd(m,n-BigInt(a))).filter(g=>g>1n);
        assert(gs.length>0,"missing CRT blocker");
        assert(gs.every(g=>primes.filter(q=>q*q<=X).every(q=>g%BigInt(q)!==0n)),"small witness in CRT uncovered hit");
        largeWitnessHits++;
      }
      cases++;
    }
  }
  return {cases,missingHits,largeWitnessHits,coveredByOtherMedium};
}
console.log(JSON.stringify(checkDelayedCRT()));
