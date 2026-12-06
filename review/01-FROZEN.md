# 1. Frozen statements, definitions, accepted background

Frozen against PR #3 head `4e482b4` (branch `research/elementary-oscillation`,
2026-12-06 16:34 CST). The branch was later rebased onto the 4.36 integration base (head `5cdef15`). Between `4e482b4` and `5cdef15` the files `research/*.md` (apart from the new PORT.md), `Finite.lean`, `Oscillation.lean` and `Audit.lean` are byte-identical (`git diff --stat`), so the review applies unchanged. This review branch sits on `5cdef15`.

## Definitions (shared by all notes)

- n ≥ 1. A *translate* is m = n − d with offset 1 ≤ d ≤ n−1, so 1 ≤ m ≤ n−1.
- **Admissible family**: A_n ⊆ [1, n) pairwise coprime (Lean: `Admissible n A`).
- **Greedy realisation, two conventions.** Scan d = 1, 2, …, n−1. Select d iff n−d is coprime
  to every earlier selected translate and, in the *zero-included* convention (Er77c, a_0 = 0),
  also coprime to n. The *no-zero* convention is ErGr80 (no coprimality with n).
  Lean: `Greedy b n A`, with b = true meaning zero included. The Lean definition gives the same
  set: membership of m is decided by A ∩ (m, n) using downward induction, which is exactly the scan.
- **Proper** term: m ≥ 2 and P⁻(m) ≤ d. This is the problem's "n − a_j divisible by some prime
  ≤ a_j". **Rough** term: m = 1 or P⁻(m) > d. P(n, A_n) = Σ_{proper m ∈ A_n} 1/d.
  P_b(n) is the greedy value.
- **Level** k(p) = k ⇔ 2^(2^k) ≤ p < 2^(2^(k+1)) (Lean: `lev p = log₂ log₂ p`).
- **Notation clash (cosmetic).** ElementaryProper uses s = 0 for no-zero and s = 2 for
  zero-included. ZeroLiminf and ElementaryZeroLiminf use c = 0 for zero-included and c = 1 for
  no-zero. Lean uses b : Bool with `shift b = 2` when b is true.

## Frozen claims under review

| ID | Source | Statement |
|---|---|---|
| C1 | ElementaryProper §1 | ∀N, ∀ admissible (A_n): Σ_{n≤N} P(n, A_n) ≤ 42N |
| C1a | ElementaryProper §1 | consequences: some n ∈ (m, 2m] has P ≤ 84; proportion with P > T is ≤ 42/T; P ≤ g(n) for almost all n whenever g → ∞ |
| C2 | ElementaryProper §2 | limsup P_b = ∞ in both conventions (n = (y+3)! + s) |
| C3 | ProperLimitingLaw | weak convergence to μ_b, means converge (mean ≤ 42), μ_b((C, ∞)) > 0, positive lower density of {P_b > C}, exponential tail of μ_b |
| C3★ | ProperLimitingLaw §2 | uniform asymptotic L1 tail estimate (★) for arbitrary admissible families |
| C4 | ZeroLiminf | progression mean ≪ (1 + log log y)/log y; liminf P_b = 0; positive lower density of {P_b ≤ ε} |
| C5 | ElementaryZeroLiminf | the same qualitative conclusions with rate O(1/√L) at y_L = 2^(2^L), using no Mertens or Brun input |
| C6 | NoAtomAtZero | Pr(V = 0) = 0; lim_{ε↓0} limsup_N (1/N)#{n ≤ N : P_b(n) < ε} = 0 |
| C7 | ExactZero | P_b(n) > 0 for n ≥ 75; exact zero lists {1,2,3,5,7,11} (no-zero) and {1,…,7,9,10,11,15,21} (zero-included) |
| C8 | PrimeReservation… | proper blocks partition the non-reserved primes; minimum prefix weights 1 and 3/2; pair-count identity |

## Accepted background (not re-proved here)

- Elementary facts: harmonic sums, finite Euler product, CRT, primorial ≤ 4^y, and the
  central-binomial bound (2t choose t) ≤ 4^t. All of these are now used inside our Lean build
  (MeanLemmas.lean, Mean42.lean), except the binomial bound, which C3 §1 uses.
- Divergence of Σ 1/p (Mathlib `not_summable_one_div_on_primes`, used by Oscillation.lean for C2).
- C4 only: the uniform bound Φ(x, y) ≪ x/log y for 2 ≤ y ≤ x (Brun-type), Mertens' product
  theorem and Chebyshev's bound. These are classical; **we did not check the cited sources.**
- C7 only: Nagura (1952), a prime in (x, 6x/5) for x ≥ 25. Classical; **we did not re-read the
  primary source.**
- Standard probability: Portmanteau, monotone convergence, Tonelli, Chebyshev, Haar measure on Ẑ.

## Prior work (credit; no priority claimed by this review)

- Problem: https://www.erdosproblems.com/460 (Er77c p.64, ErGr80 p.91). The rough-sum
  reduction is credited there to Chojecki.
- Eric Li, arXiv:2606.17955 (June 2026): exact average orders for #1210. The source-version
  nondivergence proof in PR #1 uses this paper (CI run 47704325079).
- PR #3 notes cite Banks–Ford–Tao (random sieve model), Bado (#1210 compression), Stoll's Mathlib
  formalisation of Erdős's proof that Σ1/p diverges, and the January 2026 ulam.ai note. We did not
  re-verify these citations.
