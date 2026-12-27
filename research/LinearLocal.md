# Linear sieving removes the root budget

For every fixed A and ε > 0, at every sufficiently large n and every
height H with n ≤ 2^H, the total nonroot weight is below ε if

* each nonroot has a LocalLink to an earlier member or the endpoint,
* every nonroot admitting a direct link to a root or the endpoint has
  d = n−m ≤ 2q + A for all primes q dividing m,
* the roots are pairwise coprime.

There is no limit on their count or reciprocal weight. In fact
linear_vanishing only bounds the count of even roots. The conclusion
includes rough roots and both greedy root conventions.

## Parity proof

The bit inequality gives H ≤ d², so linked ages eventually exceed every
fixed cutoff. A direct child is then odd by the test at q=2. Suppose its
parent t at age b>A shares p with it. Then

    0 < t−m = d−b < 2p.

Thus t−m=p. Both m and p are odd, forcing an even parent. At most one
such root exists by coprimality. Retain that root and all roots at ages
through A, leaving every nonroot in place. Edges to nonroots survive
unchanged. Now apply sifted_forest at the resulting bounded root count.
Its fixed preliminary cutoff is implied by d ≤ 2q+A once n is large.

The linear_parent boundary is sharp for a specified prefix A. With A=1,
n=305, H=9, t=303, m=p=101, the LocalLink has multiplier two, the parent
is odd at age two, and d=2p+A+1. Increasing the fixed prefix by one
restores the argument.

## What the sieve alone misses

unlinked_rejections applies the existing masked_loss construction on a
progression. It gives arbitrarily heavy actual rejections even after
bounded deletions, all beyond any specified initial age and satisfying
d ≤ q+1 for every prime factor q. Each shares the prime d−1 with the
age-one mark. The ages are bounded once the desired mass is fixed.
Taking n sufficiently large forces H > d² for every possible height,
excluding all LocalLinks, even to an arbitrary set of parents.

Thus replacing the link inequality by shared divisibility would be false.
These results do not decide pointwise rough or full divergence or the
weaker sieve d < 2q^D for arbitrary D > 1.
