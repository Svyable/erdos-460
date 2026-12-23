# The whole later neighborhood can have arbitrarily small weight

The strict anchored scan has positive offsets below n. A probe p has
mark x=n−p. Its later neighbors are **all** selected marks m<x sharing
a prime with x. Count a shared neighbor again for each probe it meets.

[AllFuture.lean](AllFuture.lean) proves that for any C, positive integer B
and minimum cutoff K there is an even n with K<D≤Z<n and Z≥BD,
and a set U of rejected prime probes through D such that

* the sum of 1/p over U exceeds C,
* every probe passes the six-return and height exclusions and has a
  later proper owner of a prime greater than Z,
* every later neighbor has offset greater than Z,
* the sum over p in U of the sum over **all** its later neighbors m
  of 1/(n−m) is at most 1/B,
* the selected weight on (26,Z] is at most 2^26.

These are simultaneous facts at the same n. The prime above Z is a
first hit, so the probes pass the future test for every power threshold T.

## The proof

Use the [long return construction](LongReturnTrap.lean) with L=26 to
fix a prime family of weight above C+2^26, its center b and its cutoff D.
Only then choose Z. Keep the same small residues and put n=b modulo
every prime from 27 through Z. This bounds the selected tail through Z
by the smooth-number sum. Remove selected probes at cost at most 2^26.
All factors through Z of the remaining probe marks belong to the earlier
center b. The gap is divisible by 26 times each such factor.

For each p≤D, Bertrand gives a fresh prime r in (Z·2^p,Z·2^(p+1)].
Impose n=p modulo r. These intervals are disjoint. Since r>p, its
selected owner must come later when the probe is rejected. The enlarged
CRT system uses primes only through Y=Z·2^(D+1). The primorial bound
gives n≤2^(HZ) with H=4·2^(D+1).

Now fix p. Different selected neighbors are pairwise coprime, so each
supplies a different prime divisor of n−p above Z. For k neighbors,

    Z^k ≤ n−p ≤ 2^(HZ).

If the original family has size M, choose Z≥2^(HMB). Then MBk≤Z.
Every neighbor costs at most 1/Z. Sum over at most M probes.
[FutureBudget.lean](FutureBudget.lean) gives the finite estimate.

## Consequence and limit

Even using every later shared factor and counting repeated owners with
multiplicity cannot uniformly pay these probes. The result concerns
a chosen family. It gives no bound for selected marks beyond Z that
share no factor with this family, and no control of probes required
above every fixed power of log n. Neither pointwise divergence question
is resolved. The finite scan in check_all_future.py distinguishes an
empty later neighborhood at (46,43) from a nonempty one at (76,43).
