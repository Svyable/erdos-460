# Forced owners can have unbounded unique-blocker loads

**Status:** a finite first-principles Lean development, a written elementary
construction, and independently computed exact controls. Full Erdős #460
is unresolved. The infinite prime-reciprocal argument below is not
formalized in this module. No priority claim is made.

## Finite statement in the actual anchored process

Let the strict anchored greedy predicate be `Greedy n S`, imported from
`AcquisitionFixedPoint.lean`. In particular offset 0 is selected when
n>0, and only offsets strictly below n can be selected.

Write n=m+b. Suppose K>=max(2,b), p>K is prime and 2p<m. Assume:

* every prime q<=K divides m-p;
* every prime K<q<=b+2p divides m.

Then b is selected, a=b+2p is rejected, and every prime factor q of n-a
satisfies a<4q. Moreover, for every earlier selected c<a,

    gcd(n-a,n-c)>1  iff  c=b.

Thus the intended owner is the unique earlier selected blocker, so a
fractional or integral reassignment cannot move this row to another owner.

For q<=K, the common-residue hypothesis and q<p show q divides neither m
nor m-2p: subtracting either multiple from m-p would force q|p. Hence every
prime factor of m exceeds b, making b rough-forced by the original
criterion. For K<q<=a, a common prime factor of m-2p and the masked m
divides 2p. Since q>2, this forces q=p. A common prime of n-a and n-c must
divide a-c<=a, so it is p. Actual greedy owner uniqueness then gives c=b.

The original special case m=1 mod q and p=1 mod q for q<=K is retained
as a separate finite theorem. The general common residue is needed for the
elementary explicit construction below.

A second finite theorem records a support constraint. If b is selected
and every prime in (K,L] divides n-b, then every selected c with b<c<=L
has c-b K-smooth. Otherwise a prime q>K dividing c-b also divides n-b and
n-c, contrary to pairwise coprimality of the selected marks.

## Explicit arbitrary-owner construction, without Dirichlet

Fix any integer b>=1 and put K=max(2,b). For D>K define

    M = product of primes q<=K,
    L = b+2D,
    B = product of primes K<q<=L.

Among the reduced residue classes modulo M, choose r_D that maximizes

    sum_{K<p<=D, p prime, p=r_D mod M} 1/(b+2p),

breaking ties by the least positive representative. If the prime set is
empty, choose r_D=1. This is a finite, computable choice. Since B is
coprime to M, choose the least positive k_0 with B*k_0=r_D mod M.
Replace k_0 by k=k_0+tM, with the least t>=0 for which Bk>L^3, and set

    m=Bk,   n=b+m.

For every prime p in the maximizing class, the two finite mask hypotheses
hold: q<=K divides m-p, and every K<q<=a divides B. Therefore all these
a=b+2p are quarter-rough targets, each uniquely blocked by the genuinely
rough-forced owner b. They satisfy a^2<n and a^3<64n. The construction
also gives unbounded actual endpoints as D grows.

There are phi(M) reduced residue classes. The maximizing target mass is
at least 1/phi(M) of the full prime sum. Since p>K>=b,

    1/(b+2p) >= 1/(3p).

Euler's divergence of the sum of reciprocal primes therefore proves that
the unique-blocker mass at this fixed b is unbounded as D increases.
Multiplication by b shows that its ratio to the owner's budget 1/b is
unbounded. This uses only Euler's prime reciprocal divergence and finite
pigeonhole, not an equidistribution theorem for primes in progressions.

The same endpoints have uniformly bounded selected PREFIX mass through L.
The support theorem gives

    sum_{0<c<=L, S(c)} 1/c
       <= H_b + sum_{t>=1, t K-smooth} 1/t
       = H_b + product_{q<=K, q prime} (1-1/q)^(-1).

This bound depends on the prescribed b, and not on D. It follows by
expanding a finite product of geometric series. It is a prefix bound,
not a bound for the whole sum S(n).

If a near-owner rule requires b*log n>a*log p for the listed targets,
increase k further by multiples of M until m>D^L as well. This is an
explicit integer threshold and preserves all masks. Since b>=1, a<=L
and p<=D, it gives b*log n> L*log D>=a*log p. In this enlarged family
all targets lie below L<log n. Thus the near-filtered obstruction occurs
far below the stretched-exponential blocks of the seed-retirement
reduction. No prime-counting estimate is needed for this height comparison.

## Concrete exact overcharge

For b=2 and D=47, M=2, k=1 and

    n = 11884370948172775385325268800679157
      = 2 + product of odd primes <=96.

The selected offsets through 96, recomputed using only the gcd rule, are

    0, 1, 2, 4, 6, 10, 18, 34, 66.

Take p in

    3,5,7,11,13,17,19,23,29,31,37,41,43,47.

Every a=2+2p has the unique earlier selected blocker b=2. Their normalized
charge is

    2 * sum 1/(2+2p) = 422153/421344 > 1.

D=47 is the smallest D in this particular b=2 construction for which the
listed charge exceeds one. No claim is made that this huge endpoint is
the globally smallest greedy counterexample; much smaller per-owner
counterexamples are already known.

## Hypothesis falsifiers and verification scope

The independent checker uses direct gcd selection and separately checks
all relevant small-prime mask conditions.

* Remove the owner's small-prime residue condition:
  n=212,b=2,p=3,a=8 has b rejected.
* Keep that condition but remove the target's common residue:
  n=5008,b=3,p=5,a=13 has earlier selected blockers 1 and 3.
* Remove the large-prime mask:
  n=27,b=2,p=5,a=12 has blockers 0 and 2.
* At n=105,a=6 the unique blocker is offset 0, explaining why positive
  b is required for the reciprocal-budget consequence.
* Raising the explicit overcharge endpoint by one makes b=2 unselected.

Normal and optimized Python both passed 112 actual constructed endpoints,
862 unique-blocker target rows, 72 multirow fixtures, maximizing-class
budgets, shifted smooth supports, and the deletion/perturbation controls.
The checker also exercises a maximizing residue distinct from 1:
b=3,D=17 chooses residue 5 modulo 6, with target primes 5,11,17.

The Lean module has 11 named axiom reports. Its source contains no
admissions or custom axioms. Compilation and axiom status must be taken
from the exact-head audit receipt; source inspection alone is not a
verification claim. The module does not formalize Euler's divergence,
the finite-pigeonhole asymptotic conclusion, the infinite Euler product,
or the analytic near-filter comparison.

## Exact implication ruled out, and remaining task

For arbitrary actual endpoints, no uniform bound of the form

    sum of quarter-rough rows uniquely blocked by b <= C/b

can hold with fixed C, even if b is prescribed, b is rough-forced, every
row is below the square and cubic cutoffs, the prefix cost is bounded,
and a near-owner logarithmic filter is imposed. A fractional witness
assignment has no freedom on these rows.

This does not contradict the full divergence conjecture. It identifies
why a proof must use the height of the relevant row bands and arithmetic
across owners or primes at the same endpoint. Neither bounded full-cost
endpoints nor the residual weighted Hall-cut estimate is supplied here.
