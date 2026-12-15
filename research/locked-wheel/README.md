# Smooth locked-wheel obstruction to local quarter-rough charging

Status: **finite Lean theorem + written prime-series argument**. No solution of
Erdős 460 and no claim of priority.

Base: PR #122, 5b675c136e17baf956dd2b83e941c60b3bca85b7, stacked on
PR #111, 4f3bfa490424ed1583428e233284e1d6a54e70de. Use the exact
HalfRough.Greedy true definition, including anchor 0 and strict 0<a<n.
Related drafts #95, #104, #113, #116, signed-wheel and acquisition-delay
drafts were read for scope: this is a same-owner *multi-row reciprocal*
obstruction at actual smooth endpoints, not a delay of many labels at one
rejected row. It does not use the written #95 estimate.

## Statement

For every A>=11 and H>=0 put e=A!*(H+A^3+A^2+A+1), n=6^e.
Then n>H, n>A^3, 6|n, and every prime factor of n is at most 3.
For the actual strict anchored greedy B at n:

* B(1).
* For every prime 3<q<=A, q|n-1.
* If 1<a<=A and B(a), then a-1=2^i*3^j for some i,j>=0.
* Sum of 1/a over all selected positive offsets through A is <=4.
* For every prime p>=5 with p=2 (mod 3), a=1+2p<=A is a rejected
  quarter-rough offset. OwnerTarget n 1 p holds.

The Lean file proves the finite construction, the genuine owner and
smoothness constraints, and the rational weight bound. All five hypotheses
of OwnerTarget are verified on the existing definition. The offset is
strict, 8<=a, 3Y<a with Y=3, 2b<a, a^2<n and a^3<64n. Distinct
witness primes occupy one mod-six class; the rows have spacing at least
12 and their product divides n-1. Thus no relaxed CRT assignment is used.

Proof: Fermat modulo all primes q>3 through A gives the lock. The first
positive offset 1 is always selected, since n and n-1 are coprime.
It acquires every locked prime simultaneously. If a selected a>1 had
q>3 dividing a-1, then q divides both n-1 and n-a, contradiction.
Thus a-1 is 2,3-smooth; inject the selected tail into exponent pairs and
bound by the two geometric series. Adding offset 1 costs one.

For a=1+2p, p divides both marks, so the actual owner is 1. To check
Quarter n a, suppose q prime divides n-a with 4q<=a. q=2 is impossible
by parity, q=3 by p=2 mod 3. For q>3, q<=A, so q|n-1 and hence
q|2p; necessarily q=p, contradicting 4q<=1+2p.

## Analytic consequence (written, not kernel-checked)

As A tends to infinity the billed mass
  R(A)=sum_{5<=p<=(A-1)/2, p=2 mod 3} 1/(1+2p)
tends to infinity, whereas the actual selected prefix at the SAME n
has weight <=4. For completeness, Euler products for s>1 give
log zeta(s)=sum_p p^(-s)+O(1) and
log L(s,chi_3)=sum_{p=1 mod 3}p^(-s)-sum_{p=2 mod 3}p^(-s)+O(1).
The errors are bounded uniformly for 1<s<=2 by the higher prime-power
terms. L(s,chi_3)=sum_{k>=0}[(3k+1)^(-s)-(3k+2)^(-s)] is between
1-2^(-s) and 1 by the alternating-series estimate, so its logarithm
is bounded. Since zeta(s) grows without bound as s decreases to 1,
both prime class sums grow without bound. Therefore the reciprocal
series over primes 2 mod 3 diverges, and 1/(1+2p)>=1/(3p).
This is a written argument, not a claim of formalized prime distribution.

It disproves any endpoint-uniform constant C bounding the bill of an
individual real owner by C/b, even with the exact cap, wheel, product,
and below-cubic conditions. It also disproves a bound of the form
quarter-rough rejected prefix weight <= C * actual selected prefix
weight (or +O(1)) uniformly in arbitrary subcutoffs A below the cubic
cutoff, with a fixed Y=3. This is stronger than merely refuting a
one-row-per-owner cap.

It does NOT disprove a bound charged to the entire cubic band, a
height-sensitive bound, or a bound restricted to exact squarefree
primorials with Y tending to infinity. In particular n=6^e is
not the exact 3-primorial except at e=1. The construction locks a
finite A only: no control is asserted over the remainder of the lower
band Y<a<L(n), the upper deep-rough band, or the full reciprocal sum.
Both bands must still be controlled at the same n. The enormous
height is the price of the simultaneous lock and may be useful as
the next obstruction-sensitive parameter.

## Replay

The pinned #122 workflow uses Lean 4.33.1 and Mathlib
0df444a360eaa60ab8c11dca51a86af692955474. Build the three unmodified
parent modules in order, then LockedWheel.lean with warningAsError.
Audit all nine printed declarations, including the private smooth23
lemma, against propext, Classical.choice, Quot.sound only.
No admissions. The independent replay compares direct gcd and
prime-event scans, with the huge endpoints represented exactly by
modular exponentiation. The exact gcd identity
gcd(n-a,n-b)=gcd(n-a,a-b) is what permits this, not a relaxation.
The direct full-integer controls and the normal and -O Python runs
are separate from the Lean kernel proof.
