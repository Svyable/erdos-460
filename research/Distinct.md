# Distinct expiry times at a common endpoint

Fix a real target C and an offset floor L. For a mark m ≥ 2 write
p(m) for its least prime factor and T(m) = m + p(m) for its expiry.
At endpoint n write a = n−m. Use only 1 ≤ a ≤ n−2 with a ≥ L.

**Claim.** The fraction of n < N lacking a set of offsets with all three
properties below tends to zero.

* The marks satisfy p(n−a) > a⁴.
* All expiry times T(n−a) are distinct.
* The sum of 1/a exceeds C.

The same offsets contribute to the forced rough sum and both greedy
conventions. This strengthens the requirements on the witnesses in the
existing density-one result. It does not establish pointwise divergence.
No priority claim.

## Why the fourth power helps

Sieve each position a through a⁴. The mean contribution over a common
period is V(a⁴)/a, where V(x) is the product of 1−1/p for primes p ≤ x.
Mertens gives a lower bound of constant times 1/(4a log a) for a ≥ 2.
This still sums to infinity. The variance stays at most 2. The proof
adapts PeriodVariance.lean by separating the residue a from the sieve
cutoff a⁴. For fixed a, the pair-count correction at b−a still has
nonpositive prefix sums by the divisor expansion. The later weights
V(b⁴)/b still decrease, so Abel summation gives the same row sign.
The periodic minorant theorem in DensityOne.lean then gives density
zero for low fourth-power scores.

## The collision count uses integer height

Let n < N. Suppose two surviving offsets b < a expire at n+h.
Their least primes are h+b and h+a. Both divide n+h. Since
a ≥ 2 and h+a > a⁴, we have h ≥ a³. Also 0 < h < n, since a mark's
least prime never exceeds the mark. Hence for some integer k,

    n = k(h+a)(h+b) − h,     1 ≤ k ≤ 2N/[h(h+1)].

For fixed a,b the sum of these upper bounds over h ≥ a³ telescopes
to at most 2N/a³. Sum over fewer than a choices of b. For a ≥ B ≥ 2
the resulting 2N/a² is at most 4N/[a(a+1)], so **at most 4N/B endpoints**
can have even one collision among the retained offsets. This is a union
bound. It does not require distribution of primes in short intervals.

Discarding a < B costs at most B. For any fixed B ≥ max(2,L), the
limsup of the missed fraction is thus ≤ 4/B. Now let B grow.
All offsets in one witness refer to the very same n.

The exception cannot simply be dropped. At n = 17,297,523 offsets
2 and 4 have least primes 1697 and 1699, both above the respective
fourth powers. They expire together at 17,299,218.

## Sparse transfer and the missing step

A witness at t with offsets ≥ D+1 gives the same marks to every
n in [t−D,t]. They remain rough as their offsets decrease and the
weights increase. Consequently a low endpoint rules out such witnesses
at all those future times, simultaneously for every D. For any fixed
residue r it suffices, for each C, to find a positive D such that every
sufficiently large t ≡ r mod D has this witness. This is sparse_close,
a sufficient condition, with the unproved hypothesis explicit.

The density result applies to each fixed progression as well, since
the number of exceptions up to N is o(N) and the progression contains
N/D + O(1) terms. That written consequence still allows infinitely many
exceptions on the progression. Neither (iii) nor (i) follows yet.

## Files

* Fourth.lean contains the fourth-power mean and variance.
* Distinct.lean proves the finite bound, injectivity, transfer and
  density result under the repository's Mertens lower bound.
* ExpiryDensity.lean discharges Mertens via DensityOneUnconditional.
* check_distinct.py checks independent least-factor arithmetic and the
  collision formula. The Lean negative test asserts different expiry times
  at n = 11 for marks 10 and 9. Both expire at 12. This small test
  checks the expiry definition. The larger fourth-power collision is
  checked separately in Python.

## Written extension to arbitrary long intervals

The exceptional set even has upper Banach density zero. Here are the
additional steps beyond the Lean density statement. Fix an error ε > 0.
First take B ≥ max(2,L) with 4/B < ε. Choose D ≥ B so the fourth-power
score up to D has period mean above C+B+sqrt(2/ε). The variance bound
makes its low fraction at most ε. Next choose Y ≥ D⁴ so D·V(Y) < ε,
using divergence of prime reciprocals. By a union bound at most ε of
residues modulo Y# have an offset in [1,D] without a divisor prime ≤ Y.

For the remaining residues, least primes for all D translates are
determined by the residue. Equality of two expiry times depends only
on their least primes minus their offsets. Thus a collision among
retained offsets in [B,D] on those residues repeats on the whole
progression once n > D+1. Its fraction is at most 4/B by applying
collision_bound to arbitrarily many complete periods and passing to
the limit. This argument uses the actual collision event, since the
larger counting envelope itself need not be periodic.

Outside at most 3ε of the residues, every n > D+1 has a witness.
On any interval of length H, the missed fraction is at most
3ε + (Y# + D + 2)/H, independently of its starting point.
This proves the stated extension. The period depends on the cutoff.
The estimate does not ensure a witness within distance B of every n.
