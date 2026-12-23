# The sole-blocker ratio reversal

**FALSIFIER of height-free normalized predecessor descent, not of Erdős #460.**

Write τ(p) for the actual anchored greedy owner of prime p. For every K there are n, a, b, c and prime q such that a<q, b=a+2q<n, c<a, τ(5)=c, τ(q)=b, both 5 and q divide n−a, and 5 is the only prime dividing n−a whose owner is earlier than a. Yet c/5 > K·b/q. Thus a normalized predecessor edge can amplify by an arbitrarily large factor even without a choice of earlier blocker.

## Book mechanism

Choose primes t<v both 2 mod 5, c=t+1, a=v+1, t>15K. Dirichlet and CRT provide a prime q>a such that every prime factor of u=v+2q exceeds c: impose q modulo each odd prime ≤c so that neither q nor v+2q vanishes there. Let b=u+1. Construct n>b by CRT: n≡3 mod 5, n≡a mod q; all small primes outside {5,t,v,q}∪primeFactors(u) receive residue 1, and remaining exceptional primes receive residues avoiding 1,c,a,b. The exceptional primes other than 5 exceed 4. Offset 1 then owns all the excluded labels. Every earlier 5-hit is blocked by a prime factor of its offset minus one, and c is selected. At a the sole earlier blocker is 5. The next q-hit a+q is odd and blocked by 2, so b is the first selected q-hit. The ratio exceeds c/15 because b<3q.

The height invoice matters: the product of excluded small primes divides n−1. The exceptional prime product divides 5tvqu. Hence primorial(b) ≤ (n−1)·5tvqu. This CRT construction only controls a prefix (asymptotically logarithmic in the endpoint), not the full pointwise mass.

## Certification

`RatioReversal.no_normalized_predecessor_contraction` is the unconditional theorem for the same true greedy endpoint. Lean 4.36, warning-fatal compilation and independent leanchecker passed locally; all five named audits use only standard axioms. The Python direct-gcd oracle independently checks 70 target owners across 19 constructions (including simultaneous packets), in normal and optimized mode, and the smaller counterexample n=50. The simultaneous packet generalization is only computational and written at present. No priority claim. Extends the actual packet obstruction in PR #338 and the charge framework of #337. AI-assisted.
