# Same-endpoint global owner-ratio retirement

Status: WRITTEN analytic reduction (conditional on the written all-endpoint supply and small-modulus incidence estimate in #170), exact finite regression, locally kernel-checked finite Lean core. No divergence or bounded subsequence claimed. No external registration or submission.

Parent: #170 at deb2c3e28072df1039362bb48830a32bca002c7f, AllEndpointSeedRetirement.md §2, §3, §6. The positive owner progression bound is a shifted extension of its seed bound. Compare #102, #136, #164 for the per-block label capacity and rectangular reuse; this note aggregates against the actual full cost across all high blocks, separately for small and large moduli. No inherited certification and no claim of historical priority.

## 1. Exact weighted ledger

Fix the SAME n throughout. Let X=log n, Z=X^A (A>=1 fixed), J=floor((log X)^2), R=floor(X^(1/4)), and use the complete disjoint dyadic blocks (P,2P] from #170, with u=log P>=u0=4X^(7/8), 2P<=n^(1/3), H=2JP. Keep its genuine good rows (p,j), d=n mod p+jp, c=floor(n/p)-j. Every legal label q is prime, divides c, is >Z, has b=tau(q)>0 and b<d, and is <p/R.

Write I_P(q) for the sum of 1/p over all legal incidences of q, and W(n)=sum over actual positive selected offsets b of 1/b, including the strict unit mark. No relaxed owners and no endpoint averaging. Write D(n)=sum_P (u log Z/J) sum_{good rows} 1/p as in #170.

For any actual q with b<=H, every distinct offset d in its incidence fiber has q | (d-b), b<d<=H. There are at most floor((H-b)/q) such offsets. At a fixed d the number of distinct p>P dividing n-d is at most X/u by the product of distinct primes, and each p determines j uniquely. Therefore
    I_P(q) <= ((H-b)/q) * X/(P*u) <= 2JX/(u*q).
In normalized mass units this is <= 2X log Z/q. This is valid for all q, includes repeated labels and multiple p at one offset, and excludes the artificial zero row. The new Lean source proves the shifted progression bound for the actual Ledger and the common-denominator ratio tariff/aggregation. The elementary real/log and prime-product estimates are written, not imported as Lean facts.

## 2. Retire high label/owner ratios in all blocks

Define B(P)=exp(kappa*u^3/X^2) with the fixed kappa from #170. For q<=B(P), use its written small-modulus estimate (2), which gives normalized I_P(q) << 1/q uniformly in P (discarding the suffix gain). For q>B(P), use the exact progression estimate above.

Let K_s=X and K_l=X^(5/4)*(log X)^2. Call a legal incidence high-ratio if either:
    q <= B(P) and q >= K_s*b;
    q > B(P) and q >= K_l*b.
Delete every good row having ANY such legal incidence. This avoids choosing a favorable fractional or integral assignment. The normalized mass deleted is bounded by the sum of ALL high-ratio incidences.

Small moduli: for each actual b, all its distinct labels q>Z divide n-b, so there are at most X/log Z of them. Those with q>=K_s*b have reciprocal sum at most X/(K_s*b*log Z). Sum over b, using W(n), and then over O(X) blocks. The deleted mass is
    D_bad,s << X^2 W(n)/(K_s log Z) = O_A(X W(n)/log X).

Large moduli: for each b and fixed P, its distinct q>B(P) divide n-b, hence number <= X/log B(P)=X^3/(kappa*u^3). Restrict to q>=K_l*b. The sum of 1/q over these labels and all b is <= X^3 W(n)/(kappa*u^3*K_l). By the progression bound, the normalized incidence mass in the block is
    D_bad,l(P) <= 2 X^4 log Z W(n)/(kappa*u^3*K_l).
The logs u of the disjoint dyadic blocks are spaced by log 2, so sum_{u>=u0} u^(-3) << u0^(-2) << X^(-7/4). Thus
    D_bad,l << X^(9/4) log Z W(n)/K_l
             = O_A(X W(n)/log X).
In particular D_bad,s + D_bad,l = o(X) on every same-endpoint bounded-cost sequence W(n)<=C, with constants allowed to depend on fixed A, C and kappa.

This proves the following WRITTEN conditional-on-#170-analytic-input reduction: its good normalized mass D(n)>>_A X survives removal of ALL high-ratio incidences (indeed every row touching one). Every remaining legal blocker satisfies
    q < X*b                        (q <= B(P))
    q < X^(5/4)*(log X)^2*b        (q > B(P)).
No averaging over endpoints; both bands keep the identical n. In particular all remaining owners satisfy b > Z/K_l, so by choosing a sufficiently large fixed A, any fixed polynomial initial owner window in X can be retired. The constants in #170's written supply depend on A; no uniform-in-A statement is needed or asserted.

## 3. Exact wall

This is a one-sided retirement, NOT the owner cover breakthrough. In particular it does not bound late owners with b much larger than q. The residual good rows still demand Omega(X) normalized mass; their remaining labels may be reused across targets and across blocks, and many labels may share one owner. A sufficient missing implication is exactly #170 §6, now on the reduced good rows: on the same sequence W(n)<=C, find a legal assignment sigma with sum_b (C_b^sigma-X/(sqrt(log X)*b))_+ = o(X), or establish the sufficient fractional version (fractional cover is weaker than whole-row assignment and already suffices for the contradiction, without rounding). No such implication is proved. The low-ratio restriction is genuinely weaker than this conclusion.

Falsifier to a spurious one-incidence-per-owner or per-row charge: n=73, d=3, q=2 acquired at b=1, target primes 5 and 7 are both unacquired at d=3 (their owner offsets are 8 and 24). Both divide n-d=70, so they may share an actual blocker even at one offset. This small exact fixture is not a #170 high-scale endpoint and is not a counterexample to #460. The first possible q-progression row is at d=b+q, not d=b. Ratio equality K*b=q is included in the retired class.

## 4. Reproducibility

The independent full strict factor scan is checked against the literal gcd scan at every offset for 354 endpoints. The exact Fraction tests run with python3 and python3 -O, each giving 18,546 block configurations, 18,161 genuine label incidences and 92,730 tariff checks plus shared-row and equality/perturbation controls. These include complete positive cost W(n), not just a truncated prefix. They validate finite bookkeeping only, not the analytic supply or asymptotic bound.

Lean target: research/OwnerRatioRetirement.lean, source blob 9a700167e97fe5c9dda072128542ffead9d37acb. The exact unchanged three-source dependency closure at cfbd9bc6081f2a72d2b06d9ecfecc22d24f006af was replayed locally using Lean 4.36.0 (compiler 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), with warnings as errors and exit 0. The five new named reports use only propext, Classical.choice and Quot.sound; ratio_boundary uses no axioms. This certifies the finite progression and tariff lemmas, not the written real/log/sieve estimates. The first dedicated remote run stopped before compilation because its temporary directory lacked lean-toolchain; commit cfbd9bc copies the pinned toolchain into that directory. The current exact-head remote gate must still be checked separately. No parent status is inherited. No merge or external submission.
