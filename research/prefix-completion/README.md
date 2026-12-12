# Falsifier: genuine growing prefixes plus unordered maximality do not force divergence

**Scope:** anchored strict scan. This falsifies a relaxation, NOT Erdős #460.

For every integer D0 and endpoint bound N0, there are n>N0 and a set T of offsets
in [0,n) containing the anchor 0, such that T is pairwise coprime in the
translated marks n-d, is inclusion-maximal with that property, agrees with the
true greedy scan S at every offset 0<=d<=D for some D>=D0, and has positive
reciprocal weight <=18. Moreover S(q) and not T(q) at q=D+1. In particular
there is a computable increasing sequence of such endpoints with D tending
to infinity. No quantitative relation between D and log n is asserted.

## Finite construction (kernel-certified)

Given the actual greedy prefix through D, keep it, add the terminal unit
if absent, and add each prime mark whose offset is >D and whose prime
does not divide any prefix mark. This is Complete n D S. The completion
is pairwise coprime. Any omitted mark inside the prefix has a genuinely
earlier blocker. Outside the prefix, a prime factor either divides a
prefix mark or its own prime mark is included in the tail. In the latter
case its offset cannot be <=D: if the prime had no prefix blocker it
would have been selected there by greediness. Hence every omitted mark
has a blocker somewhere, proving unordered maximality. This last blocker
need not be earlier.

The rational weight of Complete is bounded by the genuine prefix weight
plus the prime-and-unit envelope. If n is divisible by every integer
1..D and n>1, D>=1, the positive prefix is exactly {1}, of weight 1.

To force disagreement beyond the prefix, choose primes q<r, D=q-1,
n>q+r^2, n divisible by every integer <q, q not dividing n,
and r^2 dividing n-q. Every prime factor of n-q is >q: a smaller
prime would divide n and q; q itself cannot divide n-q. Thus q is
selected by the genuine greedy scan, but n-q is composite, so q is
not included in the prime-and-unit tail of Complete. All these finite
claims, including rational summation, are proved in PrefixCompletion.lean.

## Unbounded sequence (written elementary argument)

Let E(n)=sum over primes p<n of 1/(n-p). For any fixed modulus M>=1 and
residue class b, and X>=2, exchange the two finite sums:
  sum_{n<=X, n=b mod M} E(n)
    = sum_{p<X prime} sum_{n<=X, n>p, n=b mod M} 1/(n-p).
For each p the positive offsets form a progression with step M;
its first term costs at most 1 and its j-th later term at most
1/(jM). Thus the inner sum is <=1+(1+log X)/M.

Here is a self-contained crude prime-count upper bound. For m>=1,
the product of primes m<p<=2m divides binomial(2m,m), which is <=4^m.
Telescoping on powers of two gives theta(X)<=4(log 2)X, where
theta(X)=sum_{p<=X} log p. Splitting primes at sqrt X gives
pi(X)<=sqrt X+2 theta(X)/log X, and hence pi(X)<=8X/log X for all
sufficiently large X. The number of endpoints in the fixed class is
X/M+O(1). Dividing the exchanged sum by that count shows its mean
has limsup <=8, uniformly in the value of the fixed class and modulus
(the point at which the estimate applies is allowed to depend on M).
Consequently each fixed class has infinitely many n with E(n)<=16:
otherwise its mean would have liminf at least 16. This is a sequence
existence argument, not a claim about every endpoint.

For k>=1, take q the least prime >k+1 and r the least prime >q.
Choose n in the simultaneous classes
  n=0 mod (q-1)!, n=1 mod q, n=q mod r^2.
The moduli are pairwise coprime, so elementary CRT gives one class
modulo M=(q-1)! q r^2. Take the least n in this class exceeding
max(previous n, q+r^2) with E(n)<=16. This search is computable using
primality by trial division and exact rational arithmetic, and terminates
by the preceding fixed-class mean proof. Its prefix D=q-1 is at least k.
The completion's weight is <=1+E(n)+1/(n-1)<=18, and it disagrees at q.
The CRT and prime-count averaging arguments are written mathematics,
not claimed as kernel-certified by this module.

## Exact missing implication

A divergence proof cannot rely only on genuine growing prefixes,
unordered maximality, pairwise coprimality, and prime coverage.
It must exploit earlier-owner coverage beyond the certified prefix
at the actual same endpoint (or prove divergence for an arithmetic
minorant independent of that relaxation). This is not a bounded
subsequence for the actual greedy weight.

## Verification

Pinned Lean 4.36.0. Run bash research/prefix-completion/replay.sh
from a checkout. The script checks the exact parent source, the nine
named exported theorem axiom reports, absence of admissions, and
independent Python replay in both normal and optimized modes.
