# Erdős #460(iii): two same-endpoint bridges

**Status: written proofs and exact finite checks. Not Lean-certified.**
Neither #460(i) nor #460(iii) is settled here. No novelty claim.

Write (R_X(n)) for the sum of (1/a) over (1≤ a<n), (a≤ X),
such that no prime (p≤ a) divides (n-a). In particular the translate 1
passes the test. The [tail reduction](https://github.com/Svyable/erdos-460/pull/276)
allows a fixed polynomial cutoff. Work backward from the negation: find an
unbounded sequence of **actual** endpoints with uniformly bounded short mass.
Neither a bounded residue model nor an almost-all estimate supplies that.

## 1. Height cost of matching rational residue models

Fix a menu of rationals (m_i/d_i), (d_i>0), and an integer (n)
with (d_i n-m_i≠0) for every (i). At primes not dividing (d_i),
matching template (i) means (d_i n ≡  m_i (mod p)).
For any set (Q) of distinct primes matching at least one template,

```text
product_{p in Q} p  divides  product_i |d_i*n - m_i|.
```

Each prime divides at least one factor; distinct primes are coprime. Thus
for (A>1), the number of matching primes at least (A) is at most
`sum_i log |d_i*n-m_i| / log A`, and their reciprocal sum is at most
`sum_i log |d_i*n-m_i| / (A log A)`. For a fixed menu and fixed
(α>0), these bounds are (O(1)) and (O(n^{-α})), respectively,
at (A=n^α). Fixed exceptional primes do not affect the conclusion.

This does not constrain a growing menu or rule out a bounded sequence.
It rules out matching every residue in a growing polynomial-scale prime band
by lifting a fixed menu.

### Why finite-prefix matching gives no converse

For any finite set of prescribed prime residues, CRT realizes it with a
positive integer (m) and with a negative integer (-h), (h>0).
Treat each as an infinite residue profile, without requiring (a<n).
For (m), all (a>m+1) fail because (a-m≥2) has a prime divisor
at most (a). For (-h), the offsets (a=p-h) from primes (p>h)
survive, so the reciprocal sum diverges. Thus both finite and infinite
profile mass occur in every finite residue neighborhood.

A one-coordinate control: the profile (-1) has precisely the surviving
offsets (p-1) for prime (p). Changing its residue modulo 2 to 0
leaves exactly the offsets (2^j-1) for (j≥1): an even offset now fails
at 2, and for an odd offset (a), any odd prime factor of (a+1) is at most
(a). This flips divergence to a convergent geometric tail. It is a
profile statement, not a bounded sequence of positive endpoints.

## 2. A contracting subforest of least-prime descent

For a blocked offset (a), let (p≤ a) be the least prime divisor of
(n-a), and write (a=kp+r), (0≤ r<p). Then (p ∣  n-r).
If (r>0) is itself blocked, its least blocker is at most (r), hence
strictly less than (p). Every step also decreases the offset.

Fix positive integers (D,K). Retain the edge (ato r) only when

```text
p^D >= n,       1 <= k <= K,       2*D*K*r <= p.
```

At a fixed parent (r), at most (D) distinct qualifying primes can occur:
their product divides (n-r), while each is at least (n^{1/D}).
Each pair ((p,k)) specifies at most one child. At a positive parent,
each child has (1/a≤1/p≤1/(2DKr)). Hence the immediate children
have total reciprocal weight at most (1/(2r)). At zero, the immediate
positive children weigh at most (DKn^{-1/D}) in total.

Restrict the forest to (0≤ a<n), (a≤ X); every retained parent is
still in range. Iterating the factor (1/2) on levels shows that a
positive root's strict descendants weigh at most its own weight. All
positive vertices in the zero-root component weigh at most (2DKn^{-1/D}).

Let (E_X(n)) be the reciprocal weight of the blocked positive offsets
whose outgoing edges were not retained. Root classification gives

```text
sum_{1 <= a < n, a <= X} 1/a
  <= 2*(R_X(n) + E_X(n)) + 2*D*K*n^(-1/D).
```

The result is a same-endpoint bound on all retained descent chains,
not just chains of bounded length. To use it for divergence, one would
need an upper bound on (E_X(n)) leaving a divergent difference. There
is no such bound here. For example, at primorials all offsets through
the largest prime factor, except offset 1, are blocked. A successful
boundary estimate must account for such sparse prefixes rather than
require every band to contribute.

**Negative control.** Drop just the remainder inequality. For
(n=7,D=3,K=1), offsets 3 and 4 feed parent 1 via primes 2 and 3.
Their total weight (1/3+1/4=7/12 exceeds (1/2. The contraction
cannot be asserted for this enlarged edge set.

## Evidence and next check

- Rational menu: 8,730 exact divisibility checks and 8,730 mutations
  adding an explicitly nondividing prime.
- Descent: 45,762 exact positive-parent inequalities, covering 50,861
  retained edges including children of zero; the negative control fails
  without the remainder bound.
- These finite checks are sanity tests, not proof certificates.
- Lean target: isolate the coprime product and per-parent weight lemmas
  before the forest sum. Mathematical target: determine how much of
  the omitted-edge mass can actually persist at the same endpoint.

## 3. The raw forest certificate is bounded on every endpoint

Set (L=min(floor(X),n-1)≥1) and write (H_L) for the
harmonic sum through (L), (H_0=0). The bound above certifies
at most the lower-bound expression

```text
H_L/2 - E_X(n) - D K n^(-1/D).
```

**Odd endpoint.** Every odd offset (a≥3) has least blocker (p=2)
and parent (r=1). Keeping that edge requires (2DK≤2), hence
(D=K=1), but then (2^D<n). All such offsets lie in the omitted-edge
mass. Their weight is (H_L-1-H_{floor(L/2)}/2), so the
displayed certificate is at most 1.

**Even endpoint.** Every even offset has least blocker (p=2) and
parent zero. Their weight (H_{floor(L/2)}/2) is split between
the omitted-edge mass and immediate zero-children, which cost at most
(DKn^{-1/D}). The displayed certificate is at most
((H_L-H_{floor(L/2)})/2≤1/2); the difference sums at most
(lceil L/2ceil) terms, each at most (1/(lfloor L/2floor+1)).

The cap is uniform even if (D,K) are chosen separately for every
endpoint and cutoff. Merely bounding the same omitted-edge term cannot
close the problem by this inequality. Pre-sieve the offsets blocked by 2
before forming the harmonic baseline. In the surviving parity class
a blocked offset has odd least blocker; its parent (r=a-kp) remains
in that class exactly when (k) is even. Thus a repaired forest must
account for these exits, and keeping only (k=1) retains no internal
edges in that class. This rules out the shortcut, not divergence.
