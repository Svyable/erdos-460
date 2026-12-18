# Ordinary Chowla and the rough shell: exact interface

Donor: [LeanPool OrdinaryChowla, Selected.lean at 9504d6ad](https://github.com/LeanPool/lean-pool/blob/9504d6adfaeb62ecc14af523c53a188f58b55bd3/LeanPool/OrdinaryChowla/Paper/Lengths/Selected.lean). Keep its averaged, fixed-complexity scope. No pointwise Chowla estimate is imported here.

Fix A ≥ 1, n ≥ 2A. For squarefree P let W_P(x) = 1_{gcd(x,P)=1}, and define D as 1/A times the maximum, over 0 ≤ j ≤ A and k modulo P, of the absolute sum of λ(n−a) exp(2πik(n−a)/P) on A ≤ a < A+j. Here λ is Liouville.

**Written Fourier lemma.** With normalized Fourier coefficients on ℤ/Pℤ, the Fourier ℓ¹ norm of W_P is exactly L(P) = ∏_{p|P} 2(1−1/p). For prime p the coefficient of frequency 0 is (p−1)/p and all others are −1/p, by orthogonality. Under CRT the idempotents relabel each coordinate frequency by a unit, independently, so coefficients tensorize and their absolute sum multiplies. This also gives L(1)=1.

Fourier inversion bounds every masked signed prefix by A·L(P)·D. Lean's `weighted_abs_le`, applied to w(i)=1/(A+i), transfers this to the absolute masked signed harmonic sum, bounded by L(P)·D. The Fourier inversion application is written; the finite real-valued Abel inequality itself is machine checked.

**Written unsigned lemma.** For P(t)=∏_{p≤t}p and A ≤ a ≤ 2A−1,
W_{P(2A−1)}(n−a) ≤ 1_{∀ p prime, p|n−a ⇒ a<p} ≤ W_{P(A)}(n−a).
This includes n−a=1 and the boundary p=a. Sum with weights 1/a. There is no analogous naive signed sandwich: multiplying the individual inequalities by λ changes their direction on negative terms.

**Remaining adapter.** Under x=n−a, a prefix of offsets becomes a terminal interval of [u,u+A), u=n−2A+1. Use terminal sums (or differences of ordinary prefixes) with the selectable additive frequencies; prove the precise LeanPool word adapter rather than assuming it. An averaged fixed-complexity theorem needs separate uniformity estimates to vary P with X, and separate exceptional-set control to reach every n. Neither is claimed. Whole-shell signed cancellation does not even guarantee harmonic signed cancellation: for A=2 and signs (+1,−1), the unweighted sum is zero and the weighted sum is 1/6. A zero signed sum likewise doesn't specify unsigned survival mass.
