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
