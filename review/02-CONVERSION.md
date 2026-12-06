# 2. Lamport conversion (no invented lemmas, witnesses or repairs)

Each step below is a step stated in, or immediately implied by, the frozen text. Steps marked
[L] are mechanised in our build (see LEAN.md); [N] means only numerically sanity-checked.

## C1: uniform 42N bound (ElementaryProper §1)

```
THEOREM C1. ∀N ∀(A_n) admissible: Σ_{n≤N} P(n,A_n) ≤ 42N.               [L proper_mean_le_42]
<1>1. Split each proper term (n,m), p = P⁻(m), k = k(p), into
      FAR (d ≥ 4^k p) and NEAR (p ≤ d < 4^k p).                         [L hsplit]
<1>2. FAR: for each fixed n, the far sum is ≤ 2.                         [L far_per_n]
  <2>1. In a pairwise-coprime A_n, m ↦ P⁻(m) is injective (m ≥ 2).       [L minFac_injOn]
  <2>2. Each far term is ≤ 1/(4^k p).
  <2>3. Σ_{p in level k} 1/p ≤ 2^k (2^k dyadic blocks, each ≤ 1).        [L harmonic_pow_range]
  <2>4. Σ_k 2^k/4^k ≤ 2.                                                  [L far_levels, far_total]
<1>3. NEAR: Σ_n near ≤ Σ_{2≤m<N} 2k(P⁻(m)).                              [L near_fixed_m + swap]
  <2>1. Drop selection; swap the order of summation (fix m, vary n).
  <2>2. For fixed m, the offsets d ∈ [p, 4^k p) form 2k dyadic blocks.   [L near_range_le]
<1>4. Σ_{2≤m<N} k(P⁻(m)) ≤ 20N.                                          [L level_sum_le]
  <2>1. K = k(N); every term is ≤ K. If K ≤ 1 the sum is ≤ N.
  <2>2. Tail-sum identity: Σ k = Σ_{j=1}^K D_j(N).
  <2>3. D_j(N)·ℓ_j ≤ 4N, where ℓ_j = min(2^j−1, ⌊K/2⌋).                   [L tail_count]
    <3>1. k(P⁻(m)) ≥ j ⇒ m has no prime ≤ y = 2^ℓ_j.
    <3>2. Q = y# ≤ 2^(2^K) ≤ N.                                           [L primorial_two_pow_le]
    <3>3. #{m ≤ N coprime to Q} ≤ (⌊N/Q⌋+1)φ(Q) ≤ 2Nφ(Q)/Q.              [L rough_count_le]
    <3>4. φ(Q)/Q ≤ 1/H_y (finite Euler product).                          [L totient_div_mul_harmonic_le_one]
    <3>5. H_{2^ℓ} ≥ ℓ/2.                                                  [L half_le_harmonic_two_pow]
  <2>4. Σ_{j=1}^K 1/ℓ_j ≤ 2 + K/⌊K/2⌋ ≤ 5.                               [L level_constant_le]
<1>5. Total ≤ 2N + 2·20N = 42N.  QED
C1a. Corollaries: window ≤ 84 [L exists_small_in_window]; the Markov statements are one line each.
```

## C2: infinite limsup (ElementaryProper §2)

```
<1>1. y ≥ 3, Q a common multiple of 1..y+2 with Q > y+2, n = Q+s.
<1>2. For each odd prime p ≤ y, the translate m = Q−p (offset p+s) has P⁻(m) = p ≤ d.
<1>3. No earlier selected offset blocks it: any common prime divides d−e ≤ y+1, so it is p;
      for s = 2 the only candidate is e = 2, which is rejected because gcd(n, n−2) ≥ 2.
<1>4. For s = 2, m is coprime to n.
<1>5. P_b(n) ≥ Σ 1/(p+s) ≥ ½Σ1/p → ∞.
```
Already mechanised upstream in PR #3 (`greedy_proper_unbounded_above`,
`greedy_proper_large_on_progression`). We rebuilt them locally at 4e482b4; all 25 audited
theorems use only the standard axioms.

## C3: limiting law (ProperLimitingLaw)

```
<1>1. Σ_{k(p)=k, p prime} 1/p ≤ 2 (central binomial).
<1>2. (★) lim_L limsup_N (1/N)Σ T_L(n) = 0 for arbitrary admissible families.
  <2>1. Far/near split with f(k) = ⌈√k⌉. Far ≤ 2Σ_{k≥L}2^{-f(k)}.
  <2>2. Near: summation by parts with D_j(N) ≤ 4N[1/(2^j−1) + 1/B]
        (this is C1 <2>3 in another form).
  <2>3. Offsets d > D at levels < L give ≤ 2^(2^L)/D.
<1>3. Decisions through D depend on n mod lcm(1..D). V_D increases in D; E V_D ≤ 42 by C1;
      V = lim V_D.
<1>4. Weak convergence and convergence of means follow from (★) and bounded-Lipschitz test functions.
<1>5. Positive lower density ≥ 1/M from C2 on the progression; the same holds for μ_b.
<1>6. Tail: θ_k ≤ 2/(2^k−1); E[levels ≥ L] ≤ C₁(L+1)2^{-L}; Markov.
```

## C4 / C5: zero liminf

```
C4 <1>1 suppression (n ≡ −c mod Q_y ⇒ every proper p > y and gcd(d+c, Q) = 1)
   <1>2 far ≤ 1/log y  <1>3 CRT density a_y(p)  <1>4 Φ, Mertens, Chebyshev  <1>5 tail exchange  <1>6 Markov
C5 <1>1 conditioning via (★)  <1>2 suppression on the cylinder  <1>3 small-period sieve (6/B)
   <1>4 conditional level tail E f(K) = O(√L)  <1>5 far/near ⇒ O(1/√L)  <1>6 Markov
```

## C6 / C7 / C8: see sections 1–4 of the respective notes; our step numbering is in 03-FORWARD.md.
