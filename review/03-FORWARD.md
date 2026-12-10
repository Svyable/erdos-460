# 3. Forward audit (assumptions → conclusion)

The verdicts are SURVIVES, GAP (the step needs more justification, but the claim is not shown
false) and BROKEN (the step is false). Reviewer: ProofBot. This is model-assisted review, not a
referee report.

## C1: 42N bound: SURVIVES, and is now Lean-checked in our build

Every step <1>1–<1>5 was checked by hand and then mechanised end to end (`Mean42.proper_mean_le_42`,
standard axioms only; see LEAN.md). Points checked explicitly:
- <2>3: integers in level k cover the dyadic blocks i = 2^k … 2^(k+1)−1, which is 2^k blocks. ✓
- Near, for k = 0: the range [p, p) is empty, so there is no contribution. ✓
- <3>2: B·2^B ≤ 2^(2B) ≤ 2^K. The Lean version goes through y# ≤ 4^y and needs K ≥ 1. ✓
- <3>5: the text uses H_y ≥ 1 + ℓ/2. Lean uses H_y ≥ log(y+1) ≥ ℓ·log 2 ≥ ℓ/2, which suffices for the 4N/ℓ step. ✓
- <2>4: K/⌊K/2⌋ ≤ 3 for K ≥ 2 (omega); Σ 2^{1−j} ≤ 2. ✓
- The note's m ≤ N is really m ≤ N−1; this is harmless. N = 0, 1 are trivial. ✓
C1a: the window statement is mechanised (`exists_small_in_window`). The Markov and density
consequences are routine. SURVIVES.

## C2: infinite limsup: SURVIVES (Lean-checked in PR #3; we reproduced the build)

All steps were checked by hand. In particular, in <1>3 (s = 2), d − e ∈ [1, p+1] and the only
multiple of p there is p itself. Lean statement fidelity: `properWeight` = Σ over A \ roughSet,
and roughSet uses `Rough m (n−m)` = (m = 1 ∨ every prime factor of m is > n−m), which matches the
problem's restriction. The `Greedy` definition matches the scan (see 01-FROZEN).

## C3: limiting law: SURVIVES (written; not formalised)

- <1>1: primes in (t, 2t) divide C(2t, t) ≤ 4^t, so there are ≤ 2t/i of them and their
  reciprocal sum is ≤ 2/i. 2^k blocks with i ≥ 2^k give ≤ 2. k = 0 gives 5/6. ✓
- <1>2: this is the key new step. Far: #{k : f(k) = r} = 2r−1, so the tail is summable. ✓
  Summation by parts is exact. The 1/B error is 4f(K)/B → 0. The main term is → 0 in L. ✓
  The low-level tail is ≤ 2^(2^L)/D by injectivity of P⁻. ✓ The order of limits
  (L first, then D) is respected. ✓
- <1>3: gcd(n−d, n−e) = gcd(n−d, d−e); properness is a residue condition mod primes ≤ d; for
  n > D the edge cases m = 1 and m = 0 cannot arise (m = 1 is handled correctly by residues). ✓
- <1>4: the Portmanteau theorem with bounded-Lipschitz functions; h(x) = x is handled by (★)
  plus monotone convergence. ✓
- <1>5: the forcing argument only needs M | Q and Q > y+2 (Lean `greedy_proper_large_on_progression`). ✓
- <1>6: Σ_{k≥L} 2k/(2^k−1) ≤ 8(L+1)2^{-L}; C₁ = 16 works. L = ⌊(t−1)/2⌋ gives c = log 2/4. ✓

## C4: zero liminf, quantitative: SURVIVES conditional on the imported classical bounds

- Suppression <1>1: n ≡ −1 mod Q forces offset q−1 to be rough and selected, for each prime
  q ≤ y (an earlier common prime r ≤ q−2 would divide n+1 and hence q). In the zero-included
  case, n ≡ 0 mod Q. ✓ This is also numerically checked on 24,622 inputs.
- <1>2: Σ_{k>y} 1/(k log²k) ≤ 1/log⌊y⌋. This is fine inside ≪. ✓
- <1>3–<1>4: the arithmetic is correct given Φ(x,y) ≪ x/log y uniformly, Mertens and Chebyshev. **The citations were not checked (GAP-C4-cite).**
- <1>5: the tail exchange uses the uniform rough count only when exp(2^j) ≤ X. ✓

## C5: zero liminf, elementary: SURVIVES (written)

- <1>3: R ≤ z^z ≤ y_L; [D+c, 2D+c) ⊆ [1, 2D]; (2D/R + 1)φ(R) ≤ 3Dφ(R)/R because R ≤ D. ✓
- <1>4: V(y_L) ≥ e^{−4(L+1)} because −log(1−u) ≤ 2u on [0, ½] and Σ_{p≤y_L} 1/p ≤ 2L. Since
  8 log 2 > 4, Pr(K ≥ t) ≤ 4·2^{−(t−T)} for t ≥ T. ✓
- <1>5: near ≤ (6/B)E f(K) = O(√L/L). ✓

## C6: no atom at zero: SURVIVES (written)

- Witness lemma: a blocked witness would need a common prime q | d−e with q ≤ d, so q = p,
  which means p is reserved (a rough e must equal r = X mod p). ✓
- First moment: α ≥ Π_{k≤D} 2k/(2k+1) ≥ (2D+1)^{−1/2}. ✓
- Pair factors: q/(q−1) when q | t, and ≤ 1 otherwise. The pair count h(h−1)/a is checked by the
  exact identity (Lean `triangular_pair_bound`; the algebra was re-derived by hand). ✓
- Π_{q>Y}(1 + 1/(q(q−1))) ≤ e^{1/Y} for integer Y. ✓
- The finite-density version needs no limiting law. ✓

## C7: exact zeros: SURVIVES conditional on Nagura (1952) and the finite computation

The interval argument (n/3 < p ≤ (n−2)/2 forces a proper translate p or 2p) was checked. The
finite lists were reproduced independently: C greedy up to n = 60,000, and a literal gcd checker
up to n = 1,500. Both convention lists match exactly.

## C8: reservation partition / prefix obstruction: SURVIVES

The partition was checked by hand and numerically (exhaustive for n ≤ 2,500, both conventions).
The minimum prefix weights 1 and 3/2 are sharp (offset 1 is always selected; offset 2 is always
selected in the no-zero convention).
