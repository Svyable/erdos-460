# Large rough tails at finite heights

The targets in [HeightEndpoint.lean](HeightEndpoint.lean) use the original
rough set of #460. Write R(n,L) for its reciprocal weight on offsets a > L.
The cutoff below is the integer part of log base 8.

* **empty_prefix_large_tail**. Given C and K, some n ≥ K has no rough offset
  from 2 through the cutoff, and R(n, cutoff) > C.
* **frequent_tail**. Given C, for every sufficiently large X some n = X+i
  has R(n, cutoff) > C, where
  `0 ≤ i < 2^(6 (2^M (floor(log₂ floor(log₂ X))+2))²)`
  for one M depending only on C. The bound is exp(O_C((log log X)²)).
* **fresh_after_low**. Given C,T, at each sufficiently large X of rough
  weight ≤ C, a shift i of the same order (constant depending on C+T)
  gives > T outside the new cutoff from marks m with X ≤ m < X+i alone.

These are compatible with arbitrarily late low endpoints. For (iii) the
inequality on total rough weight must hold at the original X for every
large X. It would imply (i) by the established forced-set inclusion.
The large-tail witnesses pay both weights at their own endpoints.

## Proof

[HeightSieve](HeightSieve.lean) counts indices 0 ≤ i < H with d dividing
B+Ai and with every prime in a finite set S avoided. Require d coprime to
A, and each sieving prime coprime to both. Put
V(S) = ∏(1−1/p) and W(S) = ∏(1+2/p). For any depth l the deviation
from H V(S)/d has absolute value at most

    (H/d) W(S) / 2^l + (|S|+1)^l.

In the recursion remove a prime p and subtract the count with d replaced
by dp. Lower the depth only in the subtracted term. The two errors add
with multiplier 1+2/p. At depth zero the unsieved progression suffices.

[HeightLower](HeightLower.lean) takes l = 4b. If b ≥ 2, S consists of
primes ≤ 2^b and H ≥ 2^(6b²), the count at d = 1 is at least H V(S)/2.
Indeed V(S) ≥ 2^(-b) by telescoping and W(S) V(S)² ≤ 1 prime by prime.

For the empty-prefix result set Z = 2^u, P = Z#, H = 2^Z. Consider the H
endpoints n = (H+i)P with 0 ≤ i < H. Every such n is below 8^(Z+1)
by P ≤ 4^Z. The least prime of any offset from 2 through Z divides n−a.

Now take 6u² < b and 6b² ≤ Z. On offsets [2^(b−1),2^b), first sieve a
by primes through Z, then sieve n−a along i by primes in (Z,2^b].
The second step has invertible stride P modulo each remaining prime.
The two densities multiply exactly. Counting each survivor at 1/2^b
gives mean weight at least V(2^b)/8 on this band. Here V(y) denotes
the product over all primes ≤ y. [HeightBand](HeightBand.lean) proves
this without averaging over a full primorial period.

[HeightTail](HeightTail.lean) sums over M doublings of the band index b.
Mertens gives V(2^b) ≥ c/b. The harmonic sum is at least M/2, and
choosing u sufficiently large fits all bands. An average above the target
forces one multiplier to work for the entire sum.

[HeightNearby](HeightNearby.lean) instead uses step one starting at any
large X. No preliminary sieve of offsets is needed. The mean per band
is at least V(2^b)/4. Choose the first b just large enough to clear the
logarithmic cutoff throughout the interval. The largest b needed then
gives the stated length by the finite sieve bound.

Finally any contribution at X+i from marks strictly below X is at most
the rough weight at X by [past_le](DeepBlocks.lean). Subtract that budget
from a target C+T. The remaining marks were unavailable at X, so this
argument alone cannot transport their weight back to X.

The Mertens input comes from the pinned Tau Ceti theorem via
DensityOneUnconditional.lean. The elementary dyadic estimates adapt
tail/RoughLevBridge.lean. Finite controls are in check_height_tail.py.
