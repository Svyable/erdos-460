# Bounded period variance of the rough sum (Theorem A, period form) via the prefix-sign lemma

2026-12-07. Status: **Lean-compiled** in `PeriodVariance.lean` and `DensityOneUnconditional.lean`
on Lean/Mathlib v4.36.0 with Tau Ceti `d91980bd`. Every audited result reports only `propext`,
`Classical.choice`, `Quot.sound` (`PeriodVarianceAudit.lean`); no `sorry`. Exact-head CI is the
`Period variance and unconditional Theorem B` workflow. Not independently refereed.

**Scope.** This closes `hVar` in `research/TheoremBConditional.md`, so Theorem B (for every `T`,
`#{n < N : S(n) ≤ T}/N → 0` for the truncated #460 sum in either greedy convention) is
Lean-compiled **without hypotheses**, with `MertensLower` discharged from Tau Ceti's Mertens bound.
The density-one statement is already known (Li, arXiv:2606.17955); this is an independent
elementary Lean route to it. It is **not** pointwise divergence and **not** a solution of Erdős 460.
The diagonal step B2 (one density-one set along which `S → ∞`) remains unformalized.

## Where prime and composite moduli mix

Over one period `D#`, `R_D(n) = Σ_{1≤a≤D} I_a(n)/a` with `I_a(n) = 1[no prime p ≤ a divides n − a]`.
Its variance is a diagonal (`≤ Σ 1/a²`) plus cross terms `Cov(I_a, I_b)/(ab)`, `a < b`. By CRT
the joint law of `(I_a, I_b)` depends on `h = b − a` only through which primes `p ≤ a` divide
`h`, via the pair factor

    c_a(h) = ∏_{p ≤ a} (p − 2 + 1[p | h]),    mean over h:  ∏_{p ≤ a} (p − 1)²/p = φ_a²/a#.

Expanding the product over subsets `T` of the primes `≤ a` gives

    c_a(h) = Σ_T  ∏_{p ∉ T}(p − 2) · 1[∏T | h],

a nonnegative mixture of divisibility indicators for prime moduli (`|T| = 1`) and composite
squarefree moduli (`|T| ≥ 2`). Individual covariances can be positive (for example even `h`) and
are not small. The single lemma below shows that the mixture is one-sided on every prefix, which
is all the variance needs.

## The lemma

**Prefix-sign lemma** (`sum_prod_local_le`). For a finite set `S` of primes and every `H ≥ 0`,

    Σ_{h=1}^{H} ∏_{p∈S} (p − 2 + 1[p | h])  ≤  H · ∏_{p∈S} (p − 1)²/p.

## Lamport-style proof

<1>1. *CRT product count* (`card_filter_and_of_coprime`). For coprime `Q, R > 0` and predicates
`A`, `B` periodic modulo `Q`, `R`: `#{r < QR : A r ∧ B r} = #{r < Q : A r} · #{r < R : B r}`.
  PROOF: `r ↦ (r mod Q, r mod R)` is a bijection onto the product of the filtered ranges:
  injective by `Nat.modEq_and_modEq_iff_modEq_mul`, surjective by `Nat.chineseRemainder`.

<1>2. *Two-class avoidance count* (`card_avoid_two_prime`, `card_avoid_two_prod`). For a finite set
`S` of primes and integers `u, v`: `#{r < ∏S : ∀p∈S, p ∤ r−u ∧ p ∤ r−v} = ∏_{p∈S}(p − 2 + 1[p | v−u])`.
  <2>1. For one prime, the condition removes the classes `u, v` of `ZMod p`, which coincide iff `p | v − u`.
  <2>2. Induct on `S`, using <1>1 with `Q = p`, `R = ∏S` (coprime since the primes are distinct).

<1>3. *Prefix-sign lemma* (`sum_prod_local_le`).
  <2>1. `∏_{p∈S}(1[p|h] + (p−2)) = Σ_{T⊆S} ∏_{p∈T}1[p|h] · ∏_{p∈S∖T}(p−2)` (`Finset.prod_add`).
  <2>2. For distinct primes, `∏_{p∈T}1[p|h] = 1[∏T | h]` (`prod_ind_dvd`).
  <2>3. `#{1 ≤ h ≤ H : q | h} = ⌊H/q⌋ ≤ H/q`, and `∏_{p∈S∖T}(p−2) ≥ 0` since `p ≥ 2`.
  <2>4. Summing, the left side is `≤ H Σ_T ∏_{p∈T} 1/p ∏_{p∈S∖T}(p−2) = H ∏_{p∈S}(1/p + p − 2)`
        by <2>1 in reverse, and `1/p + p − 2 = (p−1)²/p`.

<1>4. *One- and two-offset counts over `D#`* (`card_roughAt_mul`, `card_pair_mul`). Write
`φ_t = ∏_{p≤t}(p−1)`, `N_a = #{r < D# : I_a(r)}`, `N_ab = #{r < D# : I_a(r) ∧ I_b(r)}`. For `t ≤ D`
and `a ≤ b ≤ D`: `N_t · t# = D# · φ_t` and `N_ab · φ_a = N_b · c_a(b − a)`.
  PROOF: split `D# = a# · ∏_{a<p≤D} p`; the conditions for primes `≤ a` are periodic modulo `a#`,
  those for primes in `(a, b]` modulo the complement; apply <1>1, then <1>2 with `u = a, v = b`
  (pair) or `u = v` (single, giving `φ`). The complement factor cancels between `N_ab` and `N_b`.

<1>5. *Covariance formula* (`Cv_eq`). For `1 ≤ a < b ≤ D`, with `V_b = φ_b/b# = ∏_{p≤b}(1−1/p)`,

    Cov(I_a/a, I_b/b) = (1/(a φ_a)) · (V_b/b) · (c_a(b−a) − φ_a²/a#).

  PROOF: substitute <1>4 into `N_ab/(ab D#) − (N_a/(a D#))(N_b/(b D#))`.

<1>6. *Row sign* (`row_nonpos`). For `1 ≤ a ≤ D`, `Σ_{a<b≤D} Cov(I_a/a, I_b/b) ≤ 0`.
  <2>1. Reindex `b = a + h`, `1 ≤ h ≤ D − a`. The weight `w(h) = V_{a+h}/(a+h)` is nonnegative and
        nonincreasing (`V_succ_le`: each extra factor `1 − 1/p` lies in `[0, 1]`).
  <2>2. `x(h) = c_a(h) − φ_a²/a#` has every prefix sum `≤ 0` by <1>3 and `φ_a²/a# = ∏(p−1)²/p`.
  <2>3. Abel summation (`abel_nonpos`): `Σ_{h≤K} w x ≤ w(K) Σ_{h≤K} x ≤ 0`, by induction on `K`.

<1>7. *Variance bound* (`periodVar_roughTrunc_le`). `Var_{D#}(R_D) ≤ 2`.
  <2>1. `Var(Σ_a X_a) = Σ_a Cov(X_a, X_a) + 2 Σ_a Σ_{b>a} Cov(X_a, X_b)` (`periodVar_sum_eq`,
        `sum_sum_symm`).
  <2>2. `Cov(I_a/a, I_a/a) ≤ E[I_a]/a² ≤ 1/a²`, and `Σ_{a≥1} 1/a² ≤ 2` (`sum_Ioo_inv_sq_le`).
  <2>3. Each row is `≤ 0` by <1>6.

<1>8. *Theorem B* (`theoremB`). Apply `theoremB_of_mertens_var` (PR #23) with `hVar` from <1>7 and
`MertensLower` from `TauCeti.exists_pos_prod_primesLE_one_sub_inv_bounds`, after identifying the
prime factors of `a#` with the primes `≤ a` (`primeFactors_primorial`).

## Relation to other notes

The one-sided prefix sign is the same observation as §1 of `FullVarianceLogShells.md` (PR #24),
which uses it with Li's sieve lemma for the dyadic-interval variance. The period version needs no
sieve and is exact, which is why it formalizes completely. It does not give the dyadic-interval
second moment, the middle prime/composite range of `PrimeWindowTransfer.md`, or any pointwise bound.

## Replay

`python3 scripts/check_period_variance.py` checks the prefix-sign inequality for the primes
`≤ a`, `a ≤ 13`, `H ≤ 3000`, and the exact period variance for `D ≤ 13` (all about 0.03–0.07),
in exact rational arithmetic. It is a regression check, not part of the proof.
