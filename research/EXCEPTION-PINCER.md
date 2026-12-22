# Erdős 460: weighted holes and the integer-height pincer

The two jaws use the same rejected centre s and endpoint n. Put
E = {prime p <= D : p does not divide n-s}. This extends
CumulativeEscape, without asserting a solution to (i) or (iii).

## Upper jaw (Euler factors, not count)

For a rough offset a > s, every prime dividing a-s is in E:
otherwise it divides both n-s and a-s, hence divides n-a at a
size <= a. The map a -> a-s is injective, and 1/a <= 1/(a-s).
Consequently the rough mass through D is at most

    product(p in E) p/(p-1) <= exp(sum(p in E) 1/(p-1)).

For the finite smooth-number sum F, let U be the part divisible by
a newly included prime p. Division by p injects U back into F and
multiplies reciprocal weights by p. Hence p*weight(U) <= weight(F);
the complement lies in the preceding smooth-number set. Rearranging
gives the Euler factor p/(p-1) instead of the crude factor 2.
This is often much smaller than 2^|E|.

## Lower jaw (height)

Let P be any finite set of primes >= Y > 1, and m = n-s > 0.
If m <= Y^K, the product of the distinct members of P dividing m
divides m, so at most K members are present. Their reciprocal sum
is at most K/Y. Thus

    sum(p in P, p not dividing m) 1/p >= sum(p in P) 1/p - K/Y.

This is a pointwise inequality, with the actual integer height, no
probability and no change of endpoint. For example, Y above
(log_2 m)^2 and K = ceil(log_2 m) give a vanishing leakage budget.

## Composition with the six-return ledger

For the even anchor s in {0,1}, the existing SixReturns ledger
charges each near blocker at most 39/40 of its reciprocal prime
weight (except the fixed prime 3). Combining that exact ledger with
the finite height bound shows that the mass of distant probes is
at least

    (sum(p in P) 1/p - K/Y)/100 - full_weight(n) - 102

for P in the prime band [max(5,Y),D], s+D<n and n-s<=Y^K.
This links the same endpoint and does not add bounds from different
sequences. When n-s is even, every remaining blocker is at least
14 of its own prime steps away (SixReturns.far_only). The resulting
neck is bounding this distant-probe mass uniformly or paying for
it with selected mass; the weighted holes alone do not suffice.

### Elementary moving-cutoff consequence

No asymptotic prime-number theorem is needed to make the lower jaw grow.
Let D=floor(n/2), m=n-s, K=ceil(log_2 m)+1, and Y=max(5,K).
All integers up to D are supported by the primes up to D, so their
harmonic sum H_D is bounded by the full prime Euler product.
For the small primes up to Y, write the odd integers as 2j+1 and use

    ((2j+1)/(2j))^2 <= (2j+1)/(2j-1).

The right side telescopes, so the small-prime Euler product is at most
2 sqrt(Y+1). The remaining factors satisfy p/(p-1)<=exp(2/p).
Together these give

    sum(Y<p<=D, p prime) 1/p >= (1/2) log(H_D/(2 sqrt(Y+1))).

The right-hand side grows as at least (1/4) log log n - O(1), since
H_D>=log(D+1) and Y=O(log n). Also m<=Y^K and K/Y<=1. Therefore
height_distant_mass, with s=n mod 2, implies the unconditional written
pincer

    full_weight(n) + distant_mass(n,s,D) >= (1/400) log log n - O(1).

In particular if (i) is false, the distant-probe mass grows unboundedly
along any bounded-full subsequence. This is different from merely
requiring many exceptional primes at a fixed centre. The remaining
mathematical problem is to charge these distant blockers at a uniform
rate across the actual moving cutoff. The displayed asymptotic
specialization uses elementary harmonic/log inequalities on paper;
the finite same-endpoint inequality is certified by `moving_pincer`.
The local warning-fatal Lean theorem `combined_diverges` proves the
full eventual quantifiers for *combined* selected + distant mass at
D=n-(n mod 2)-1, using the explicit logarithmic height parameter and
the standard elementary harmonic sum lower bound. The separate
quantitative specialization at D=floor(n/2) remains written.

## Do the jaws meet? No: an exact falsifier

Even an arbitrarily high reciprocal exception budget does not by
itself force mass in an arbitrary finite prefix. For every C and
minimum endpoint K choose D using divergence of the prime reciprocal
sum. Let n be a sufficiently large factorial, divisible by every
prime <= D. In the anchored greedy convention every offset a in
[2,D] is rejected by a prime divisor of a which divides n. Offset 1
is forced. At rejected centre s=2 every odd prime <=D is exceptional
because it divides n, not n-2. Thus the hole mass is > C while the
full selected prefix weight is precisely 1.

This falsifies the proposed unqualified implication
"large weighted exceptions => large selected prefix mass".
It does NOT falsify Erdős 460, since the construction spends an
enormous endpoint height for a fixed prefix. To close the actual
conjecture, one must exploit a moving cutoff comparable to the
endpoint height and the expiry/ownership of the exceptions.

### Comparison with the parallel ReturnSupply lane

The merged-in base also contains `research/ReturnSupply.lean`, which uses
Mertens' prime-reciprocal estimate to obtain a stronger **polylogarithmic
cutoff** (the power is chosen after the target mass). Those endpoints
are separate and should be independently audited. The contribution here
is the explicit finite height leakage and the elementary, quantitative
moving-cutoff alternative via the odd-integer product, not priority for
the abstract full-plus-distant divergence statement. Neither route
settles full or rough divergence by itself.
