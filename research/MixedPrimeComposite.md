# Mixed prime/composite fluctuations in the rough truncated sum

2026-12-07. Written proof candidate, AI-assisted research with Sven Hardy Benson.
Builds on the profinite model and second-moment machinery of
[RoughCenteredFluctuations.md](RoughCenteredFluctuations.md) (PR #4) and
[RoughDensityDivergence.md](RoughDensityDivergence.md) (PR #6).
No Lean certification except for the parity lemma in
[MixedPrimeComposite.lean](MixedPrimeComposite.lean), no independent referee
review, no novelty claim. This is a density-level fluctuation analysis, NOT a
pointwise result: it isolates one term of the variance budget and determines
exactly where it vanishes, where it is positive, and which of Li's
obstructions it touches. The original problem https://www.erdosproblems.com/460
remains open in this work.

## 0. Setup: the mixed term

Let X be Haar-uniform in the profinite integers, I_d(X) = 1 iff X − d avoids
every prime ≤ d (the translate is rough at cutoff d), a_d = E I_d =
∏_{p≤d}(1 − 1/p), w_d = a_d/d, R_D = Σ_{1≤d≤D} I_d/d, m_D = Σ_{1≤d≤D} w_d.
The offset d = 1 is neither prime nor composite; I_1 = 1 is certain, so it
contributes the constant 1 and zero covariance, and is excluded below.

Split the sum by the arithmetic type of the offset:

    R_D^P = Σ_{p≤D, p prime} I_p/p,     R_D^C = Σ_{d≤D, d composite} I_d/d,
    m_D^P = Σ_{p≤D} a_p/p,              m_D^C = Σ_{d≤D, comp} a_d/d.

The **mixed prime/composite fluctuation** is the cross-covariance

    M_D := Cov(R_D^P, R_D^C)
         = Σ_{p prime ≤D} Σ_{d comp ≤D} Cov(I_p, I_d)/(p d),
    Cov(I_p, I_d) = E[I_p I_d] − a_p a_d.

It is the unique term of the variance budget coupling the prime offsets to
the composite bulk. The variance decomposes as

    Var(R_D − m_D) = Var(R_D^P) + Var(R_D^C) + 2 M_D.

The pair ratio is exact. For distinct offsets u, v, writing t = |u − v| and
ρ(u,v) := E[I_u I_v]/(a_u a_v), the per-prime factors of §3 of
RoughDensityDivergence.md and §2 of NoAtomAtZero.md give, with the prime
q = 2 made explicit,

    ρ(u,v) = [2 if u ≡ v (mod 2), 0 otherwise]
             · ∏_{q odd, q≤min(u,v)} r_q(u−v),
    r_q = q/(q−1)            if q | (u−v),
    r_q = 1 − 1/(q−1)^2      otherwise.

Equivalently, with H(m) = ∏_{q odd, q≤m}(1 − 1/(q−1)^2) and
K(t) = ∏_{q odd, q|t}(1 + 1/(q−2)),

    ρ(u,v) = 2·H(min(u,v))·K(u−v)   (same parity),
    ρ(u,v) = 0                      (opposite parity),

since ∏_{q|t} q/(q−1) divided by ∏_{q|t}(1 − 1/(q−1)^2) is
∏_{q|t}(q−1)/(q−2). Note K(t) = 1 iff t is a power of 2, and K(t) ≥ 4/3
otherwise. H(m) decreases to

    c_odd = ∏_{q odd prime} (1 − 1/(q−1)^2) = 0.6601…,

computed over primes < 10^4 (partial product 0.66017, tail factor > 0.9999),
so 2·c_odd − 1 > 0.32.

## 1. Parity annihilation: half the mixed term is exactly zero

**Theorem (exact, deterministic).** Let p be an odd prime and d an even
composite, min(p,d) ≥ 2. Then I_p·I_d = 0 identically — in the profinite
model and for every actual finite input n.

*Proof.* p and d have opposite parity, so the translates n − p and n − d have
opposite parity: one of them is even. That translate has the prime divisor 2,
and 2 ≤ min(p,d), so it is not rough at its cutoff. ∎

Consequently the even half of the mixed term is closed-form and negative:

    M_D^even := Σ_{p odd prime} Σ_{d even comp} Cov(I_p, I_d)/(p d)
              = −m_D^P · m_D^{C,even}.

No estimation is involved. The same argument holds for actual integer n, not
just the model: for fixed n, at most one of a prime offset and an even
composite offset can be rough-selected. This is the only part of either Li
obstruction that is removed exactly (see §5).

The Lean file MixedPrimeComposite.lean proves the deterministic heart:
opposite-parity offsets force one even translate ≥ 2, hence one offset
cannot be rough at a cutoff ≥ 2 (only the primality of 2 is used).

Edge case p = 2: the prime 2 is perfectly coupled to even composites.
I_2 = 1 iff n is odd, and I_d = 1 for even d forces n odd, so I_2·I_d = I_d
(ρ = 2 exactly); for odd d, I_2·I_d = 0. Hence the prime 2 alone contributes
(1/4)(m_D^{C,even} − m_D^{C,odd}) > 0 to M_D, of order log log log D.

## 2. Odd–odd positive correlation: a uniform lower bound

**Theorem.** Let p be an odd prime and d an odd composite. Then

    ρ(p,d) ≥ 2·c_odd > 1.32,     Cov(I_p, I_d) ≥ (2·c_odd − 1)·a_p·a_d > 0.32·a_p·a_d.

*Proof.* Same parity gives the factor 2; the odd-prime product is at least
H(min) ≥ c_odd (dividing factors are ≥ 1, non-dividing factors are the
partial product of (1 − 1/(q−1)^2), which decreases to c_odd). ∎

This is a finite-u rough correlation with u = 2: the entire effect is the
q = 2 factor. It does not vanish as D → ∞ — every odd–odd prime/composite
pair is positively correlated by a factor bounded away from 1, at every
scale. It is Li obstruction (ii) in miniature (see §5).

## 3. Two-sided bound on the mixed term

Write M_D = −m_D^P·m_D^{C,even} + M_D^{odd}. Then

    (2·c_odd − 1)·m_D^P·m_D^{C,odd}  ≤  M_D^{odd}
        ≤  5·(e^{3/4} − 1)·m_D^P·A_D + C_0,

where A_D = Σ_{d≤D} w_d and C_0 is an absolute constant. The lower bound is
§2 summed. For the upper bound: ρ − 1 ≤ 2K(t) − 1. Pairs with p − d a power
of 2 have K = 1 and contribute at most their total weight, which is O(1) by
the elementary estimate Σ_k 1/(d ± 2^k) ≤ (log₂ d + 2)/d + O(1/d) summed
against w_d ≤ 1/d. For the remaining pairs K ≥ 4/3, so ρ − 1 ≤ 5(K − 1),
and the divisor expansion of K − 1 with the grouping argument of
RoughDensityDivergence.md §3 gives
Σ_{a>1 odd} c′(a)/a ≤ e^{3/4} − 1 < 1.12 with c′(a) = ∏_{q|a} 1/(q−2),
using Σ_{m≥3} 1/(m(m−2)) = 3/4.

Weight asymptotics (Mertens + partial summation; a_d ~ e^{−γ}/log d):

    m_D^P ~ e^{−γ}·log log log D,
    m_D^{C,even}, m_D^{C,odd} = (1/2 + o(1))·m_D^C,
    m_D^C = (1 + o(1))·e^{−γ}·log log D.

The even composite weight exceeds the odd composite weight at every scale,
the gap being O(log log log D) (the odd primes eat the odd side); the o(1)
above is at the glacial rate (log log log D)/(log log D). Computed with exact
a_d: at D = 2000 the composite weight splits 71/29 even/odd
(m_D^{C,even} ≈ 0.49, m_D^{C,odd} ≈ 0.20), so at every computable scale the
exactly-annihilated half is the larger half.

**Conclusion of this section:** the two-sided bounds do not determine the
sign of M_D. Worst-case |M_D| is of order (log log D)(log log log D), but
the true size is expected to be much smaller (§4). The sign of the mixed
term is genuinely open at the precision of the divisor-expansion bounds.

## 4. Mean-zero over shifts; the mixed term is long-range

For each odd prime q, averaging r_q over the difference t uniform mod q
gives exactly

    E[r_q] = (1/q)·q/(q−1) + (1 − 1/q)·(1 − 1/(q−1)^2) = 1.

Hence E[ρ − 1] = 0 averaged over the shift: half the pairs (opposite parity)
contribute −1, half (same parity) contribute on average +1, and the mixed
term is a balanced fluctuation, not a drift. Within one dyadic block
[2^j, 2^{j+1}) the prime weight is ~ e^{−γ}/(j^2 ln 2) and the composite
weight ~ e^{−γ}/j, so the within-block mixed covariance is O(j^{−3}),
summable over j. The cumulative M_D is therefore dominated by cross-block
pairs: the mixed fluctuation is long-range in scale.

For scale: the pure-composite even–odd annihilation is the dominant item of
the variance budget, of order (log log D)^2 (the opposite-parity composite
pairs contribute −a_d a_e with total mass ~(1/4)(m_D^C)^2). The mixed term,
worst-case order (log log D)(log log log D), is a lower-order correction to
it. It does not dominate the fluctuation budget — but it is the unique term
coupling the prime offsets (which carry the fresh randomness entering at each
scale) to the composite bulk.

## 5. Which obstruction it touches

Li (arXiv:2606.17955v2) names two obstructions blocking a full
variance/divergence result for the neighbouring problem: (i) the
shifted-prime second moment for d > √(2N); (ii) finite-u rough correlations.
The mixed term touches both, in opposite directions.

* (i) Shifted-prime second moment. The mixed term IS the prime-vs-composite
  shifted second moment: E[I_p I_d] is governed by the shift p − d and its
  divisor structure. Half of it — the opposite-parity pairs — is exactly
  zero, deterministically, for finite inputs as well as in the model. That
  is a genuine piece of (i) removed exactly: any future shifted-prime
  estimate only needs the same-parity case. The same-parity half survives,
  controlled only in mean (E[r_q] = 1), not pointwise.

* (ii) Finite-u rough correlations. The odd–odd lower bound ρ ≥ 1.32 is a
  u = 2 effect that persists at all scales. It fattens the low tail:
  positive correlation between the prime and composite parts makes "both
  small" more likely than independence, which abets exceptional sequences
  on which the truncated sum stays small. The even annihilation pulls the
  other way and thins the low tail. The mixed term is the precise locus of
  this tug-of-war, and its net sign is the unresolved piece.

What a bound on the mixed term would unlock:

* (a) M_D = o(m_D^P·m_D^C) would say prime and composite fluctuations
  decouple at leading order. The route is the conditioning argument of
  RoughCenteredFluctuations.md §2 applied to the split sum (see §6).
* (b) Determining the sign of M_D is equivalent to beating the
  divisor-expansion bound on the odd side by a constant factor — the odd
  side must be measured, not just bounded.
* (c) The deterministic half-removal of (i) is already banked and transfers
  to finite inputs exactly; it needs no further work.

## 6. Sharpest next gap

Prove split concentration for the mixed block product: for a dyadic block
[D, 2D), with P, C the prime/composite block sums,

    E|P·C − E[P]·E[C]| ≤ η_D·E[P]·E[C],   η_D → 0,

at the same rate as the conditional-variance bound in
RoughCenteredFluctuations.md §2 (condition on residues mod small primes;
the residual mixed correlation is then controlled by the divisor expansion).
That lemma would reduce the mixed term from a worst-case
(log log D)(log log log D) object to a lower-order one, supply the missing
input for a split variance budget (prime part, composite part, mixed part
separately), and decide whether the even annihilation or the odd–odd
positive correlation wins. Until it is proved, the honest repo story is
unchanged: density-one divergence at written level, pointwise 460 open,
with the mixed term isolated but its sign unresolved.

## Verification and scope

* The parity lemma (MixedPrimeComposite.lean) is verified by `lean` (exit 0,
  no errors/warnings), no sorry, depending only on the standard axioms
  [propext, Classical.choice, Quot.sound]: it is pure Nat arithmetic and
  uses no Mathlib import (Mathlib is not built in this environment; the
  lemma does not need it). It is stated for the `Rough` predicate of
  Finite.lean in the form that only the prime 2 is used; the full `Rough`
  implies the stated form by taking p = 2.
* The pair-ratio formula, the c_odd computation (0.66017 over primes < 10^4),
  and the D = 2000 weight split (71/29) were computed/executed, not
  asserted; the asymptotic weight statements are Mertens + partial
  summation, standard.
* Everything else is written-only: the two-sided bound, the mean-zero
  computation, and the obstruction analysis are proofs at the level of
  RoughDensityDivergence.md, not Lean-checked and not independently
  refereed. No novelty claim; the random residue sieve model is
  Banks–Ford–Tao, https://arxiv.org/abs/1908.08613.
