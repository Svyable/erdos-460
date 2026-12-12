#!/usr/bin/env node
// SPDX-License-Identifier: MIT
// Independent exact finite replay for same-endpoint shifted owner profiles.
// Number arithmetic stays within safe integers at n<=500; products use BigInt.
// No analytic supply, asymptotic excess estimate, or proof certification is inferred.

function checkOwnerSlotResultant() {
  "use strict";
  const require = (ok, what) => { if (!ok) throw new Error(what); };
  const gcd = (a,b) => { while(b) [a,b]=[b,a%b]; return a; };
  const cache=new Map([[1,[]]]);
  function factors(x) {
    if(cache.has(x)) return cache.get(x);
    const saved=x, out=[];
    for(let q=2;q*q<=x;q++) if(x%q===0) {
      out.push(q); while(x%q===0) x/=q;
    }
    if(x>1) out.push(x);
    cache.set(saved,out); return out;
  }
  function isPrime(q) { const fs=factors(q); return q>1&&fs.length===1&&fs[0]===q; }
  function scan(n) {
    const selected=[],tau=new Map();
    for(let a=0;a<n;a++) if(selected.every(b=>gcd(n-a,n-b)===1)) {
      selected.push(a);
      for(const q of factors(n-a)) {
        require(!tau.has(q),"duplicate actual owner"); tau.set(q,a);
      }
    }
    const selected2=[],tau2=new Map();
    for(let a=0;a<n;a++) {
      const fs=factors(n-a);
      if(fs.every(q=>!tau2.has(q))) {
        selected2.push(a); for(const q of fs) tau2.set(q,a);
      }
    }
    require(JSON.stringify(selected)===JSON.stringify(selected2),"gcd versus factor history");
    require(tau.size===tau2.size&&[...tau].every(([q,b])=>tau2.get(q)===b),
      "gcd versus factor owners");
    return {selected,tau};
  }
  const product=xs=>xs.reduce((v,x)=>v*BigInt(x),1n);
  let endpoints=0,configurations=0,labelIncidences=0,multipleLabels=0,mixedDiagonals=0;
  let improvesTrivialOwnerCap=0,largeLabelUniqueDiagonal=0;
  let firstMixed=null;
  for(let n=2;n<=500;n++) {
    const {selected,tau}=scan(n); endpoints++;
    const ps=Array.from({length:Math.min(n,81)-2},(_,i)=>i+2).filter(isPrime);
    for(const b of selected) {
      if(b===0) continue; // All charges use positive actual owners.
      const M=n-b,qs=factors(M);
      for(let ai=0;ai<ps.length;ai++) {
        const p=ps[ai];
        if(!(b<tau.get(p))) continue;
        require(M%p!==0,"actual late-target freshness");
        for(const r of ps.slice(ai+1)) {
          if(!(b<tau.get(r))) continue;
          const a=Math.floor(n/p),c=Math.floor(n/r);
          const K=p*r,E0=p*(n%r)-r*(n%p)+b*(r-p);
          require(E0===K*(a-c)-(r-p)*M,"balanced signed determinant");
          // The least nonnegative supported slot of each label.
          // This is a finite control family, not an exhaustive slot search.
          const used=qs.map(q=>({q,i:a%q,j:c%q})).filter(({i,j})=>
            i<8&&j<8&&i<a&&j<c&&
            b<n%p+i*p&&n%p+i*p<tau.get(p)&&
            b<n%r+j*r&&n%r+j*r<tau.get(r));
          if(used.length===0) continue;
          const J=1+Math.max(...used.flatMap(({i,j})=>[i,j]));
          const cap=J*K+b*(r-p);
          const hs=[...new Set(used.map(({i,j})=>i-j))];
          for(let h=1-J;h<J;h++) {
            const E=E0-K*h;
            require(E!==0,"all profile diagonals nonzero");
            require(Math.abs(E)<cap,"strict full-window determinant envelope");
          }
          const Q=product(used.map(({q})=>q));
          const resultant=product(hs.map(h=>Math.abs(E0-K*h)));
          require(BigInt(M)%Q===0n,"distinct prime product divides actual owner mark");
          require(resultant%Q===0n,"label product divides occupied-diagonal resultant");
          require(Q<BigInt(cap)**BigInt(hs.length),"strict occupied-diagonal power bound");
          for(const {q,i,j} of used) {
            require((E0-K*(i-j))%q===0,"actual slot difference sign");
            require((a-i)%q===0&&(c-j)%q===0,"both actual cofactors");
            labelIncidences++;
            if(q>2*J-2) {
              let count=0;
              for(let h=1-J;h<J;h++) if((E0-K*h)%q===0) count++;
              require(count===1,"large label has a unique full-window diagonal");
              largeLabelUniqueDiagonal++;
            }
          }
          configurations++;
          if(used.length>1) multipleLabels++;
          if(hs.length>1) {
            mixedDiagonals++;
            if(firstMixed===null) firstMixed={n,b,p,r,J,used,diagonals:hs,
              primeProduct:String(Q),resultant:String(resultant)};
          }
          if(BigInt(cap)**BigInt(hs.length)<=BigInt(M)) improvesTrivialOwnerCap++;
        }
      }
    }
  }
  // Existing equal-slot positive control, preserved under the new statement.
  const positive=scan(43);
  for(const [q,j] of [[2,1],[3,0]]) for(const p of [11,13]) {
    const d=43%p+j*p;
    require(positive.tau.get(q)===1&&1<d&&d<positive.tau.get(p),
      "positive actual two-label common-slot family");
    require((Math.floor(43/p)-j)%q===0,"positive cofactor");
  }
  require(6n<145n,"positive same-slot product");
  // Actual counterexample to dropping the old equal-slot hypothesis.
  const n=463,b=1,p=13,r=17,J=7;
  const fixture=scan(n),qs=[2,3,7,11],ip=[1,2,0,2],jr=[1,0,6,5];
  const E0=p*(n%r)-r*(n%p)+b*(r-p);
  const es=qs.map((q,k)=>E0-p*r*(ip[k]-jr[k]));
  require(JSON.stringify(es)===JSON.stringify([-80,-522,1246,583]),"mixed-profile determinants");
  const rowKeys=new Set();
  for(let z=0;z<qs.length;z++) {
    const q=qs[z];
    require(fixture.tau.get(q)===b,"mixed-profile actual owner");
    for(const [target,slot] of [[p,ip[z]],[r,jr[z]]]) {
      const d=n%target+slot*target,c=Math.floor(n/target)-slot;
      require(0<=slot&&slot<J&&slot<Math.floor(n/target)&&b<d&&d<fixture.tau.get(target),
        "mixed-profile positive late row");
      require(c%q===0,"mixed-profile exact cofactor");
      const legalOwners=[...new Set(factors(c).filter(label=>
        label!==target&&fixture.tau.get(label)<d).map(label=>fixture.tau.get(label)))];
      require(legalOwners.length===1&&legalOwners[0]===1,
        "complete row neighborhood is singleton owner 1");
      rowKeys.add(target+":"+slot);
    }
  }
  const Q=product(qs),R=product(es.map(Math.abs)),cap=J*p*r+b*(r-p);
  require(Q===462n&&Q>=BigInt(p*r+b*(r-p)),"old equal-slot envelope falsifier");
  require(R===30335215680n&&R%Q===0n&&Q<BigInt(cap)**4n,
    "new mixed-profile resultant control");
  require(rowKeys.size===7,"distinct target-slot rows are counted once");
  // Ordinary reciprocal row mass in this finite control is 3/13+4/17.
  // This is not the high-block analytic normalization.
  require(3*17+4*13===103&&13*17===221,"same-owner reciprocal row mass 103/221");
  // Removing target lateness allows a zero determinant and destroys strictness.
  const lateE0=2*(43%3)-3*(43%2)+(3-2);
  require(positive.tau.get(2)===1&&lateE0===0,"nonzero requires late target");
  require(gcd(42,Math.floor(43/2)-Math.floor(43/3))===7&&2*3+(3-2)===7,
    "old strict bound reaches equality without freshness");
  // Repetition may not manufacture distinct prime factors.
  require(2n**8n>145n&&42n%(2n**8n)!==0n,"repeated-label product falsifier");
  const perturb=scan(464);
  require(qs.some(q=>perturb.tau.get(q)!==1),"adjacent endpoint breaks the owner bundle");
  // Empty occupied-diagonal sets have product one, so a strict bound needs nonemptiness.
  require(product([])===1n&&!(1n<1551n**0n),"empty-profile strictness boundary");
  // Small labels can lie on multiple diagonals; the 2J-2 condition has a purpose.
  let q2Diagonals=0;
  for(let h=1-J;h<J;h++) if((E0-p*r*h)%2===0) q2Diagonals++;
  require(q2Diagonals>1,"unqualified diagonal uniqueness is false");
  require(endpoints===499&&configurations===44337&&labelIncidences===53172&&
    multipleLabels===8021&&mixedDiagonals===6091&&improvesTrivialOwnerCap===1028,
    "stable independent replay counts");
  return {status:"PASS",endpoints,configurations,labelIncidences,multipleLabels,
    mixedDiagonals,improvesTrivialOwnerCap,largeLabelUniqueDiagonal,firstMixed,
    actualMixedControl:{n,b,p,r,J,primeProduct:String(Q),oldEnvelope:225,
      determinants:es,occupiedResultant:String(R),newEnvelope:cap,
      completeLegalOwnerSet:[1],distinctTargetSlotRows:7,reciprocalRowMass:"103/221"},
    controls:["actual gcd/factor histories","all profile diagonals nonzero",
      "occupied resultant divisibility","strict uniform bound","equal-slot falsifier",
      "late-target zero determinant","repeated prime","endpoint perturbation",
      "empty-profile boundary","small-label diagonal reuse"]};
}

console.log(JSON.stringify(checkOwnerSlotResultant(), null, 2));
