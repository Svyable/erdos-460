# Erdős 460(iii): when small-prime data can hide divergence

Write (R(n)) for the reciprocal mass of offsets (1\le a<n) for
which every prime (p\le a) fails to divide (n-a).

## Lean-checked step

At an even endpoint (n), assume every odd prime (p\le y<n) divides
(n+1). The rough offsets up to (y) are exactly (2^k-1) for
(k\ge1), and their reciprocal mass is at most 2.
This applies to one less than an odd primorial. Moreover,
(a\mapsto a+1) bijects rough offsets at an even (n\ge2) with
rough offsets greater than one at (n+1). The source checks both
pointwise directions and the parity restrictions. In particular, in
ordinary mathematics the change in total mass is
(1-\sum_{a\text{ rough at }n}1/(a(a+1))); a bounded subsequence at
even endpoints would therefore be equivalent to one at odd endpoints.

## Written result: rational residue limits

A prime-residue profile (x=(x_p)_p) calls (a\ge1) a survivor if
(a\not\equiv x_p\pmod p) for every prime (p\le a).
If actual endpoints have bounded (R(n)), any limit of their residues
along a subsequence tending to infinity has finite survivor mass: each
fixed prefix eventually stabilizes exactly.

Suppose (x_p=u/v\pmod p) at all but finitely many primes, where
(u,v) are coprime and (v>0). Then:

| Rational center | Profile survivor mass |
| --- | --- |
| Noninteger | Infinite |
| Nonnegative integer | Finite |
| Negative integer (u), (x_2=u\bmod2) | Infinite |
| Negative integer (u), (x_2\ne u\bmod2) | Finite |

For integer centers, take (S) to contain all exceptions and 2. If
(u\ge0), then for (a>u) all prime factors of (a-u) are at most
(a), so a survivor has (a-u) supported on (S). The corresponding
reciprocal sum converges by the finite Euler product. For (u<0) and
mismatched parity, every survivor (a\ge2) has (a-u) even. For
(a>|u|), every prime divisor of that even composite is at most (a).
Again (a-u) is supported on (S), and (1/a\le2/(a-u)).

For the other two cases include the prime divisors of (v) in (S).
At each odd (p\in S) choose a residue for (a) avoiding both (x_p)
and (va-u=0\pmod p); there are at most two forbidden residues.
Choose (a\bmod 2) avoiding (x_2). If (va-u) is odd let (d=1).
Otherwise (v) is odd and this occurs only in the noninteger case
with (v\ge3); refine modulo 4 so (va-u\equiv2\pmod4) and take
(d=2). CRT gives a class (a=a_0\pmod L) with
(L=2d\prod_{p\in S,\ p\ne2}p). The positive values of
(q=(va-u)/d) run through a coprime progression modulo (vL/d).
For large (a) we have (q>a) (because (v>d), or because
(v=d=1) and (u<0)). If (q) is prime then (a) survives: for
(p\notin S), (a\equiv x_p) would imply (p\mid dq); for
(p\in S) we already avoided the forbidden residues.
The classical divergence of reciprocal primes in a coprime
progression finishes this direction.

These are statements about fixed-prefix limits, not uniform bounds
on actual endpoints. The unresolved mass can move to offsets whose
size tends to infinity with the endpoint. This is not a proof of
460(iii), nor a novelty claim.
