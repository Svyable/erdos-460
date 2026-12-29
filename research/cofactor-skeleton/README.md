# Erdős #460: an anchored cofactor-injection bridge

**2026-12-12. Classification: finite unconditional theorem (Lean proof candidate pending
exact-head replay), paper corollary (weighted), full Erdős #460 remains OPEN.**

## Exact convention

Fix (n\ge 2). Start with offset (0), then scan (a=1,\ldots,n-1)
in order and retain (a) iff (n-a) is coprime to (n) and to each
previously retained translate. In `Finite.lean`, (A) is the corresponding
finset of translated integers (m=n-a\in[1,n)), and
`Greedy true n A` is the anchored rule.

The anchor-augmented family (B=A\cup\{n\}) is pairwise coprime.
By `Finite.prime_used`, every prime (p<n) divides some element of (B).

## Cofactor injection (finite, no analysis)

**Theorem.** Suppose (n\le T^2). For any anchored greedy family (A),

\[
\#\{p:\ p\text{ prime},\ T\le p<n,\ p\notin A\}\le T-1.
\]

**Proof.** If (p) is missing, choose its (unique) owner (m_p\in B)
with (p\mid m_p). This owner cannot equal (p): a selected owner
(p\in A) contradicts the definition of missing, while the anchor
(n) is strictly larger than (p). Write
(m_p=k_pp). Then (2\le k_p\le T), since
(m_p\le n\le T^2\le Tp).

If two different omitted primes (p,r) had (k_p=k_r=k\ge2), their
owners would be two distinct elements (kp,kr\in B), both divisible
by (k), contradicting pairwise coprimality of (B). Hence the
cofactor assignment is injective into \(\{2,\ldots,T\}\). \(\square\)

## A stronger prime-factor charging theorem (written, not yet Lean-certified)

Let \(\pi(T)\) denote the number of primes at most \(T\). The preceding
bound can be sharpened from \(T-1\) to **\(\pi(T)\)**:
\[
\#\{p:\ p\text{ prime},\ T\le p<n,\ p\notin A\}\le\pi(T)
\quad(n\le T^2).
\]

For each omitted \(p\), write its owner \(m_p=p k_p\) with
\(2\le k_p\le T\) and choose a prime factor \(q_p\mid k_p\).
Then \(q_p\le T\). If \(q_p=q_r\) for two distinct missing primes,
their owners share a prime divisor. Pairwise coprimality of
\(A\cup\{n\}\) forces \(m_p=m_r\). But then the common owner
would be divisible by two distinct primes \(p,r\ge T\). Since
\(pr>T^2\ge m_p\), this is impossible. Thus the \(q_p\) are distinct
primes in \([2,T]\), proving the stronger bound.

This also yields the stronger uniformly valid reciprocal inequality
\[
0\le\varepsilon(n)\le
\frac{2(\pi(T-1)+\pi(T))}{n}
\le\frac{4\pi(T)}{n},
\qquad T=\lceil\sqrt n\rceil.
\]

The injection to **cofactor primes** is a separate *written* theorem:
the proposed Lean file currently targets the earlier integer-cofactor
form only; it has not yet passed exact-head Lean verification. Do not transfer proof status to the stronger form.
The exact greedy regression tests both mappings and the sharper bound.

**Next Lean bridge (statement only, no admission introduced):**

```lean
theorem anchored_missing_large_primes_sharp {n T : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hn : n ≤ T*T) :
    ((Finset.Ico T n).filter (fun p => p.Prime ∧ p ∉ A)).card ≤
      ((Finset.Icc 2 T).filter Nat.Prime).card
```

The missing formal implication is the distinctness of selected owners
for two different primes \(p,r\ge T\): a common owner would be divisible
by \(pr>T^2\). This must be proved before applying pairwise-coprime
ownership to the small prime factors of \(k_p\) and \(k_r\).


**Falsifier for a tempting shortcut.** The cofactor \(k_p\) need not
be prime. For \(n=21\), the selected offset \(a=1\) has translate
\(m=20=4\cdot5\), and missing prime \(p=5\) is owned by \(20\).
Thus the cofactor is \(k=4\), which is composite. The valid argument
charges a *prime factor* of the cofactor, not the cofactor itself
as a prime.

### Lean proof architecture

The proposed module `CofactorSkeleton.lean` separates four statements:

1. `anchored_pairwise`: extend `A` by the anchor `n`.
2. `anchored_cofactor_injection`: inject arbitrary markers to the
   bounded integer cofactors. No primality or factorization used here.
3. `anchored_prime_owner`: every prime below `n` is owned by
   `insert n A`, using the exact greedy rule.
4. `anchored_missing_large_primes`: compose the three bridges.

The first three are structural; only the fourth is the quantitative
actual-greedy corollary. No `sorry`, `admit`, or new axioms are intended.
The exact `#print axioms` replay must pass before calling this Lean-certified.

## Prime skeleton: an exact weighted reduction

Let
\[
S(n)=\sum_{m\in A}\frac1{n-m},\qquad
P(n)=\sum_{\substack{p<n\\p\text{ prime}}}\frac1{n-p},
\]
and let (C(n)) denote the contribution of (m\in A) that are not
prime, including (m=1). Define the omitted-prime loss
\[
\varepsilon(n)=\sum_{\substack{p<n,\ p\text{ prime}\\p\notin A}}
  \frac1{n-p}.
\]
Then, identically, (S(n)=P(n)+C(n)-\varepsilon(n)).

Every omitted prime is at most (n/2). Indeed, if (p>n/2),
its only positive multiple at most (n) is (p) itself, and the owner
cannot be the anchor (n>p). Hence (p\in A). There are at most (T-1)
primes (p<T), and at most (T-1) omitted primes (p\ge T) by the theorem.
Every omitted prime thus has (n-p\ge n/2), giving
\[
0\le\varepsilon(n)\le\frac{2}{n}\cdot2(T-1)
  =\frac{4(T-1)}n.
\]
With (T=\lceil\sqrt n\rceil), the loss is (O(n^{-1/2})),
**uniformly in every endpoint**, without any analytic number theory.

**Status of this paragraph:** complete written argument. Formalizing
the weighted identity and the real reciprocal bound is still a
separate Lean task.

## What this settles, what it cannot settle

- It proves a finite combinatorial limit on how many large primes can
  be absorbed into composites, including the anchor-owned primes.
- It transfers the entire prime-translate reciprocal weight into
  the greedy sum with a vanishing additive error.
- It does **not** prove (S(n)\to\infty), nor an explicit bounded
  subsequence, and cannot alone replace an endpoint-uniform bound on
  (C(n)+P(n)).
- The remaining apex-critical implication is an endpoint-uniform
  lower bound on the composite contribution *or* a constructed sequence
  on which that contribution and the prime convolution are jointly bounded.
  Neither follows from a finite cofactor count, which loses positions
  and reciprocal weights.

## Falsification and reproduction

Run `python3 research/cofactor-skeleton/replay.py` to execute the
actual anchored offset scan with an independent prime-factor owner map.
The replay verifies the integer and prime-factor cofactor injections, exceptional-prime budget,
half-endpoint locality and reported boundary examples. It is a regression
test, not a substitute for the Lean kernel.

Context: [Erdős #460](https://www.erdosproblems.com/460),
the canonical `Finite.lean` in this repository and prior open owner-wheel
draft #122. No claim of independent novelty, peer review or a solution.
