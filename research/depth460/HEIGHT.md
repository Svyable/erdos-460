# A single exception across the whole centered scan

Assume H ≥ 4, n > H and every prime through H divides n−2.
Use the anchored scan, strict offsets a < n. The horizon H stays fixed
while a runs all the way to n−1. This extends the centered retry calculation
and uses the parity idea also present in ../half-rough-reserve.

**Theorem.** Among selected offsets a > 3 with a−2 composite, at most
one has any prime factor of a−2 at most H. In particular at most one
has a−2 < (H+1)². More generally, except for that same single offset,
a−2 ≥ (H+1)^k when a−2 is composite with k prime factors counted with
multiplicity. No fresh exception is allowed in a later band.

**Proof.** For an odd prime p with p+2 ≤ 2H+2 and p+2 < n, a rejection
requires a prime q dividing n−(p+2) and the gap to an earlier owner b.
If q ≤ H then q divides p, so q=p and b=2, impossible since the anchor
rejects 2. Otherwise the gap is less than 2q, hence equals q. Now b is
even and only 0 is possible. Thus rejection is equivalent to p+2 being
prime and dividing n. The endpoint is sharp at n=92, H=6, a=15,
where 1 owns 7.

Suppose a−2 has a proper prime divisor p ≤ H. It is odd by anchor
coprimality. Since p divides both n−a and n−(p+2), offset p+2 must
have failed. Thus p+2 is prime and divides n, forcing p+2 > H.
Only one odd p lies in (H−2,H]. Two exceptions would share that p
in their selected translates. At n=182, H=6 the exception occurs at
a=27, where 5²=25 and 7 divides n.

**Rough height.** If a > 3 is rough, every prime of a−2 exceeds H,
even when a−2 is prime. Every prime of n−a exceeds a. Writing k,j
for the respective factor counts gives the same-integer constraint

    n ≥ (H+1)^k + 2 + ((H+1)^k + 3)^j.

The unit translate has j=0. This is a necessary condition. The missing
step for (iii) is a lower bound on reciprocal mass actually realized
across the permitted depths for arbitrary endpoints. The centered
assumption alone does not cover them. Neither (i) nor (iii) is settled.

Run bash verify_height.sh using Lean 4.36.0 for local build, audit,
independent replay, negative test and finite controls. No Comparator
or priority claim.
