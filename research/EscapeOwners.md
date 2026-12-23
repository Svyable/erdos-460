# Deleting ownership neighborhoods at a growing cutoff

Fix a delay budget B. Put L = floor(log₂ n), k = floor(log₂ L / 1600),
T(j) = 2^(2^j), X = T(k), Y = X⁴, D = T(400k).
Use s = n mod 2. After seeing the anchored greedy scan A, forbid **any**
X or fewer integers S in [1,n]. Delete all selected marks sharing a
prime with any of them, and discard every probe with a key owned by
any deleted mark.

**Theorem** (PowerWindow.escape). Uniformly in S, the full selected
weight plus the sum of 1/(s+p) on the surviving slow probes Y < p ≤ D
tends to infinity. A probe is a rejected prime-offset test at d = s+p
with the earlier four-return and height exclusions. A key is a prime
q dividing n-d with q > d or with some power greater than D dividing n-d.
Each surviving probe has a later selected proper mark m divisible by a
key. That mark is coprime to every member of S, and every later selected
key owner satisfies ω(m)(n-m) > Bd.

**Proof.** The prime factors of S number at most XL. Pairwise
coprimality of the selected marks assigns each to at most one mark.
Thus the deleted marks together carry at most XL² ≤ Y distinct keys.
Each key hits at most twice. Two offsets below q cannot agree modulo q,
and two hits at powers above D agree modulo the smaller power and so
coincide. The entire deletion costs at most 2Y/Y.

Write P for the reciprocal sum of primes in [5,D] missing n-s.
The four-return, height, missing-key and delay estimates leave at least
(3/200)P − (2+2B)W − 105 slow weight, where W is the full selected
weight. The analytic height estimate applies since (log₂ D)⁴ ≤ L.
Discarding p ≤ Y costs at most the reciprocal prime sum up to Y.
By Mertens, P minus 100 times that sum tends to infinity, even after
allowing for the prime divisors of n-s. This proves the claim.

In particular S may contain the first X consecutive marks below or
including n. Since log₂ L < 1600(k+1), X eventually exceeds every
fixed power of L. The deletion applies at this same n.

**Remaining gap.** The surviving weight uses 1/d. The later selected
weight uses 1/(n-m), potentially much smaller, with repeated owners
counted only once. With bounded rough weight, rough_escape replaces W
by proper selected weight in the conclusion. Neither conclusion by itself
forces rough or full divergence.

## Reverse transfer on both sides

PowerWindow.obstruction strengthens the consequence of W ≤ R. There
is a subfamily U of surviving probes of arbitrarily large mass and a
set T of selected marks containing **every** selected neighbor of U,
earlier or later, even via a non-key prime. For every V ⊆ T,

    mass(probes in U touching V) ≥ B weight(V).

The left side counts each probe only once. To see this, maximize

    mass(probes whose selected neighbors all lie in T) − B weight(T)

over T ⊆ A. Taking T = A gives the baseline. Comparing the maximizer
with T minus V gives all the inequalities at once. In particular an
argument that finds even one under-supplied group in every such large
closed family would suffice for (i). This is a necessary condition on
bounded endpoints. It does not manufacture a bounded endpoint.
