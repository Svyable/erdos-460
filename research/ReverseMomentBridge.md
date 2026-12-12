# Reverse bridge: a second-moment target for the primorial middle

Written conditional reduction, not a proof of divergence. Let n=P(Y), D=floor sqrt(n-1), S the actual selected offsets Y<a<=D. Use the qualifying assigned distinct witness primes R_a of live PR43 (72e67ff67ed28a400afadac8103fb898c4b7a89d), whose written simultaneous-prefix sieve gives total H=sum_a sum_{p in R_a}1/p >= c log Y. All assignments must be actual earlier blockers; the sieve input is not Lean-certified here.

Leap to the far side: if W=sum_{a in S}1/a <= C on an unbounded sequence, then Cauchy-Schwarz forces M=sum_a a (sum_{p in R_a}1/p)^2 >= c^2(log Y)^2/C. This is a necessary concentration of reciprocal witness mass on the actual owners, not on arbitrary prime labels.

Build back using a delay cutoff K=K(Y) tending to infinity with K=o(log Y). Let H_far=sum_{a,p:a>Kp}1/p, and R'_a={p in R_a:a<=Kp}. Define the ordered off-diagonal moment

    J_K=sum_{a in S} sum_{p,q in R'_a,p!=q} a/(pq).

The diagonal contribution to M_near is <=K sum_{a,p in R'_a}1/p=O(K log Y), by distinct prime ownership and Mertens (all witness primes <=D<n). Hence if H_far=o(log Y) and J_K=o((log Y)^2), then H_near>=c log Y/2 and M_near=o((log Y)^2), forcing W>=H_near^2/M_near -> infinity. More precisely, along a bounded-W sequence, either H_far>=c log Y/2 or J_K >= c^2(log Y)^2/(4C)-O(K log Y). This is an explicit necessary dichotomy, with constants inherited from the sieve and prime harmonic upper bound. It excludes bounded primorial subsequences only, not arbitrary inputs.

The off-diagonal target can be strengthened to a purely common-integer sum independent of witness choice:

    J*_K=sum_{Y<a<=D, gcd(a,n)=1} a * sum_{p!=q, p,q>Y, p,q>=a/K, p,q<=D, pq|n-a} 1/(pq),

where p,q are primes and pairs ordered. J_K<=J*_K by actual owner divisibility and nonnegativity. The stronger target may be false or too costly; no claim of its asymptotic size is made. Crucially the actual pq divisibility is retained, not replaced by product height. For fixed pair p,q, eligible a are in one residue class modulo pq, and a<=K min(p,q); for Y>K, that range has length <pq. Thus at most one a contributes per pair, even across all owners. The exact spacing is certified by CrossPrimeIncidence.unique_pair_hit. This uniqueness alone is not a useful asymptotic upper bound on J*_K: the sum over all possible pairs is too large. The next missing estimate is the weighted count of pairs whose least positive CRT residue is <=K min(p,q), with n=P(Y), plus the far-delay mass bound. Do not assume random residues or independence. No new asymptotic estimate, no new Lean declaration; the Cauchy-Schwarz reduction and diagonal estimate are written. Existing pair spacing replay: lean -DwarningAsError=true research/CrossPrimeIncidence.lean (4.36.0).
