# Integer-residue rigidity and the extra-anchor obstruction

Base 70d833df35c76fa355398c5545412ef413c5ec8b (merged PR #92).
No full resolution of #460. All finite assertions refer to the actual
anchored Greedy predicate imported from AcquisitionFixedPoint, including
zero with zero cost. TranslatedGreedy is the existing exact membership
form of Finite.Greedy true. The new real translated sum is exactly the
Finset reciprocal sum of its marks; no change to the problem convention.

## Unconditional exclusion, not merely finite evidence

Fix r>=2. If n>D and every prime <=D divides n-r, any prime p>r with
r+p<=D forces offset r+p accepted. Indeed a possible earlier blocking
prime divides both n-r and n-(r+p), so it is p. Its only possible earlier
hit is r, but r is rejected by the anchor (a prime divisor of r also
divides n). Negative integer residue -r, r>0, instead forces p-r: any
blocking prime would have to equal p, larger than the offset itself.
Thus finite prime reciprocal mass is transported to actual selected
offsets, with a loss at most two in the positive case and none in the
negative case. Mathlib's divergence of the reciprocal prime series
provides arbitrarily large finite prime sets outside any fixed cutoff.

For each fixed integer r other than 0 and 1, every unbounded sequence
with residues eventually agreeing with r modulo each fixed prime has
W(n)->infinity. Precisely: for each real C there is a finite D such
that if the stated agreement holds through D and n>D, W(n)>C.
The Lean theorems translated_positive_escape and
translated_negative_escape prove the full real-valued threshold
assertions, not just finite lower bounds. In particular every fixed
shift P(Y)+r other than 0 and 1 diverges; the primorial corollary
is immediate because every prime <=Y divides P(Y). For r=0 and 1,
the strict agreement prefixes are {1} and {1,2}, respectively (with
the latter understood through D+1). No bound on their full sums follows.

## Finitely many exceptional residues

WheelAgreement n r M D says M>0, r<=n, gcd(n-r,M)=1, and every
prime <=D not dividing M divides n-r. Thus M includes exactly the
exceptional prime labels, not necessarily squarefree. For p>max(r,M),
put d=r+M*p<=D<n. No prime dividing M divides n-d, and every other
prime <=d dividing n-d must equal p. If r was rejected, p has a
selected owner e=r+k*p with 1<=k<=M (either d itself or an earlier
owner). Distinct p>M have distinct such owners: if i*p=j*q with
1<=i,j<=M then primality forces p=q. Hence each costs at least
1/((M+1)*p). The same argument applies to a restricted greedy scan
as long as its final candidates satisfy the fixed restriction.
The full threshold theorem restricted_wheel_escape is Lean-checked;
translated_wheel_escape is its ordinary anchored specialization.

Conversely, if r is selected, any later selected d with d-r<=D
has all prime divisors of d-r dividing M (selected_center_smooth).
This gives a written bounded-prefix estimate H_r +
prod_{q|M prime}(1-1/q)^(-1), by the finite-prime geometric series.
It is NOT a bound beyond the agreement cutoff. Thus a limit residue
pattern equal to a fixed nonnegative r outside a fixed finite
exception set has bounded limiting prefix weight exactly when its
center r is selected. In this last statement the limiting selection
bits exist by finite-prefix periodicity; the lower implication is
the proved uniform threshold, the upper uses the written product
estimate. The negative-residue finite-exception generalization is
not claimed.

## Relate the two exceptional shifts by one extra anchor

Let S be the anchored scan at n, T the anchored scan at n+1.
The shifted predicate T(d+1) is exactly the restricted scan at n
requiring gcd(n-d,n+1)=1. This follows by removing offset zero of
the new scan, NOT by assuming monotonicity. Any changed decision
has a decreasing alternating ancestry of conflicts terminating at
a direct root: S(r) and gcd(n-r,n+1)>1. A root's witnessing prime
q divides n+1 and n-r, so q<=r+1. Distinct roots have distinct
witnessing primes by actual selected-owner uniqueness. Lean proves

    sum_{r direct root} 1/r <= sum_{q prime | n+1} 1/(q-1).

On a primorial-type n (all primes <=Y divide n) the root set starts
at r>=Y, and the shifted scans agree at every d+1<=Y.
On exact n=P(Y), the RHS is <= log(n+1)/(Y log(Y+1))=O(1/log Y)
using the elementary product of distinct prime factors and Chebyshev.
This last estimate is written, not Lean-formalized. The root cost
does not bound descendant mass. The reciprocal weighting of d and
d+1 differs by at most sum_{d>=1}1/(d(d+1))=1; hence a bounded
total changed harmonic mass would transfer boundedness between the
two shifts, but such stability is not proved.

## Killed route: unrestricted anchor-cascade stability

Written construction, with the restricted wheel-to-weight step
Lean-certified. For each Y>=2 and arbitrary sufficiently large
prime q == 1 mod P(Y) (Dirichlet), let r=2q-1 and let M be the
product of primes <=r other than q. For a large finite D, prescribe
n by CRT through primes <=D+1 as follows:
- n=0 mod p for p<=Y;
- n=r mod q and every prime p>r;
- at other primes Y<p<=r choose a residue different from r and -1.

All choices exist (p>=3). r==1 mod every small anchored prime,
so these conditions imply WheelAgreement, and n+1 has exactly q
as a prime divisor <=D+1. Add a multiple of the CRT modulus so
n>D^2. Offset r is selected in the old scan: the only possible
blocking prime <=r is q; its only earlier nonnegative hit q-1 is
positive even and hence anchor-ineligible. Therefore the unique
direct root through D is r, with weight 1/r. The old prefix is
uniformly bounded for fixed r,M by the smooth-distance estimate.
In the restricted scan r is removed; for p>max(r,M), the final
candidate r+M*p<=D is permitted by the extra anchor (a common
prime of n+1 and n-d would be <=D+1 and hence q, but q does not
divide M*p). The restricted-wheel theorem now supplies distinct
positive selected owners e=r+k*p, 1<=k<=M, within the prefix.
Their reciprocal mass is arbitrarily large as D grows for fixed
r,M. Thus the symmetric-difference harmonic mass through D can
be made arbitrarily large with only one direct root, even among
multiples of P(Y); moreover r can be arbitrarily large. This
kills a uniform cascade bound based solely on wheel saturation
and direct-root mass, including one with an arbitrary fixed
constant amplification. It does NOT kill stability for exact
primorials (the CRT height is engineered) or assert a bounded
full sum for any sequence.

## Verification and remaining wall

Local core: Lean 4.36.0, strict warning-as-error, 9 named audits.
Local analytic modules: Lean 4.35.0-rc2, Mathlib revision
065356127b1dc0016f66b7283ce0ce2c4055aa55, strict warning-as-error,
26 named audits (including core); standard axioms only.
The pinned repository toolchain is 4.36.0 with Mathlib v4.36.0.
Pinned Mathlib CI is added but is separate from the local receipt.
No full Lake build, external submission, merge or novelty claim.

    bash research/integer-residue/check.sh --core
    lake env bash research/integer-residue/check.sh
    python3 -O research/integer-residue/replay.py

Exact independent tests: 2999 successor inputs, 293 fixed residue
forcing tests, primorials 7..37 (including 2,724,103 offsets at 37),
415 distinct wheel owners and 335 smooth offsets; three engineered
one-root fixtures. The finite root-perturbation errors on exact
primorials are small, but the engineered controls show why they
cannot be promoted to uniform stability on all multiples.

The remaining actual #460 wall is still full pointwise lower
weight or a bounded unbounded sequence. In the fixed-shift primorial
family only 0 and 1 survive, with a nonvacuous exact relation. For
more general bounded sequences the fixed residue exclusion applies
only when its hypotheses hold, not to arbitrary profinite limits.
A positive proof still needs quantitative acquisition/rough mass
in the unrestricted middle band (not an average over inputs).
A negative proof needs a bounded full middle on a real sequence,
not a finite agreement prefix or a designed residue profile.
