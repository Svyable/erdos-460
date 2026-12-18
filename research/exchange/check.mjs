// Independent arithmetic and exact integer-scaled weight checks for ExchangeCore.
// Run with Node; no packages or disabled-by-optimization assertions.
function runExchangeChecks() {
  function check(ok, label, data = {}) {
    if (!ok) throw new Error(`${label}: ${JSON.stringify(data)}`);
  }
  function gcd(a, b) {
    while (b) [a, b] = [b, a % b];
    return a;
  }
  function gcdBig(a, b) {
    while (b) [a, b] = [b, a % b];
    return a;
  }
  function denominator(n) {
    let d = 1n;
    for (let k = 1n; k <= BigInt(n); ++k) d = (d / gcdBig(d, k)) * k;
    return d;
  }
  function primeFactors(m) {
    const ps = [];
    for (let p = 2; p * p <= m; ++p) {
      if (m % p === 0) {
        ps.push(p);
        while (m % p === 0) m /= p;
      }
    }
    if (m > 1) ps.push(m);
    return ps;
  }
  function rough(m, a) {
    for (let d = 2; d <= m; ++d) if (m % d === 0 && d <= a) return false;
    return true;
  }
  function admissible(n, A) {
    return new Set(A).size === A.length &&
      A.every(x => x > 0 && x < n) &&
      A.every((x, i) => A.slice(i + 1).every(y => gcd(x, y) === 1));
  }
  function replace(A, R) {
    return [...new Set([...A.filter(x => R.every(m => gcd(m, x) === 1)), ...R])];
  }
  function weight(n, A, D) {
    return A.reduce((s, m) => s + D / BigInt(n - m), 0n);
  }
  const counts = {
    maximum_n: 18, admissible_sets: 0, rough_insertions: 0,
    genuine_conflicts: 0, two_blocker_numerators: 0,
    two_factor_insertions: 0, simultaneous_replacements: 0,
    maximal_sets: 0, anchored_compatibility: 0,
    perturbation_pairs: 0, hypothesis_nulls: 0, shared_blocker_fixtures: 0
  };
  for (let n = 2; n <= counts.maximum_n; ++n) {
    const D = denominator(n);
    const roughEndpoints = Array.from({length:n - 1}, (_,i)=>i + 1).filter(m=>rough(m,n-m));
    for (const m of roughEndpoints) {
      check(gcd(m, n) === 1, "anchor compatibility", {n,m});
      for (let x = m + 1; x <= n; ++x) {
        check(gcd(m, x) === 1, "earlier-prefix compatibility", {n,m,x});
        ++counts.anchored_compatibility;
      }
    }
    let maximum = -1n;
    let maximizers = [];
    function visit(A, next) {
      ++counts.admissible_sets;
      check(admissible(n,A),"enumerator admissibility",{n,A});
      const WA = weight(n,A,D);
      if (WA > maximum) {maximum = WA; maximizers = [A.slice()];}
      else if (WA === maximum) maximizers.push(A.slice());
      const R = roughEndpoints.filter(m=>!A.includes(m));
      for (const m of R) {
        ++counts.rough_insertions;
        const a = n-m;
        const conflicts = A.filter(x=>gcd(m,x)>1);
        const labels = conflicts.map(x=>gcd(m,x));
        check(new Set(labels).size===labels.length,"gcd labels injective",{n,m,A});
        for (const x of conflicts) {
          const d = gcd(m,x);
          check(a+d<=n-x && 2*a<n-x,"whole-divisor and doubled gap",{n,m,x,d});
          ++counts.genuine_conflicts;
        }
        for (let i=0; i<conflicts.length; ++i) {
          for (let j=i+1; j<conflicts.length; ++j) {
            const b=n-conflicts[i], c=n-conflicts[j];
            check(a*(b+c)<b*c,"strict exchange numerator",{n,m,A,b,c});
            ++counts.two_blocker_numerators;
          }
        }
        const ps = primeFactors(m);
        if (ps.length<=2) {
          check(conflicts.length<=2,"two-support blocker count",{n,m,A,ps});
          const B = replace(A,[m]);
          check(admissible(n,B),"single replacement admissible",{n,m,A,B});
          check(weight(n,B,D)>WA,"two-factor positive actual gain",{n,m,A,B});
          ++counts.two_factor_insertions;
        }
      }
      const B = replace(A,R);
      check(admissible(n,B),"simultaneous replacement admissible",{n,A,R,B});
      const gain = R.reduce((s,m) =>
        s + D/BigInt(n-m) - primeFactors(m).reduce((v,p)=>v+D/BigInt(n-m+p),0n),0n);
      check(weight(n,B,D)-WA>=gain,"simultaneous prime-cost lower bound",{n,A,R});
      ++counts.simultaneous_replacements;
      for (let m=next; m<n; ++m) {
        if (A.every(x=>gcd(m,x)===1)) visit([...A,m],m+1);
      }
    }
    visit([],1);
    for (const A of maximizers) {
      check(roughEndpoints.filter(m=>primeFactors(m).length<=2).every(m=>A.includes(m)),
        "mandatory rough endpoints in every maximizer",{n,A});
      ++counts.maximal_sets;
    }
  }
  // Same endpoint and same selected set. Changing n destroys roughness and reverses the gain.
  const m=6, A=[3,4];
  check(rough(m,7-m) && admissible(7,A), "positive perturbation premises");
  check(weight(7,replace(A,[m]),denominator(7))>weight(7,A,denominator(7)),
    "positive perturbation gain");
  check(!rough(m,10-m) && admissible(10,A), "negative perturbation premises");
  check(weight(10,replace(A,[m]),denominator(10))<weight(10,A,denominator(10)),
    "negative perturbation gain");
  counts.perturbation_pairs=1;
  // Loss of pairwise coprimality breaks both blocker counting and divisor-label injection.
  const badA=[2,3,4], labels=badA.map(x=>gcd(6,x));
  check(!admissible(7,badA) && labels.every(d=>d>1) &&
    new Set(labels).size<labels.length, "pairwise-coprimality null");
  // A weak doubled-gap inequality only allows equality of reciprocal budgets.
  check(1*(2+2)===2*2, "strict-boundary null");
  counts.hypothesis_nulls=2;
  // One selected endpoint can block two rough insertions; it must be deleted just once.
  const sn=35, sA=[6], sR=[33,34], sB=replace(sA,sR), D=denominator(sn);
  check(sR.every(m=>rough(m,sn-m)) && admissible(sn,sA) && admissible(sn,sB),
    "shared-blocker premises");
  check(sR.every(m=>gcd(m,6)>1) && sB.length===2 && !sB.includes(6),
    "shared-blocker deletion once");
  const gain = sR.reduce((s,m)=>
    s+D/BigInt(sn-m)-primeFactors(m).reduce((v,p)=>v+D/BigInt(sn-m+p),0n),0n);
  check(weight(sn,sB,D)-weight(sn,sA,D)>=gain,"shared-blocker lower bound");
  counts.shared_blocker_fixtures=1;
  // Roughness alone does not imply positive exchange gain: six actual blockers.
  const fn=30031, fm=30030, fA=[30028,30027,30025,30023,30019,30017], fD=168n;
  check(rough(fm,fn-fm) && admissible(fn,fA), "six-blocker falsifier premises");
  check(fA.every(x=>gcd(fm,x)>1), "all six actual blockers");
  check(fA.map(x=>fn-x).join(",")==="3,4,6,8,12,14", "six-blocker offsets");
  check(fA.every(x=>fD%BigInt(fn-x)===0n), "exact six-blocker common denominator");
  check(weight(fn,fA,fD)===173n && weight(fn,replace(fA,[fm]),fD)===168n,
    "six-blocker negative gain");
  const primeCharge=primeFactors(fm).reduce((s,p)=>s+fD/BigInt(1+p),0n);
  check(primeCharge===173n, "sharp prime-cost certificate");
  counts.rough_negative_gain_fixtures=1;
  return {status:"PASS",...counts,
    scope:"Independent finite regression checks; not a proof or a novelty claim."};
}
console.log(JSON.stringify(runExchangeChecks(), null, 2));

