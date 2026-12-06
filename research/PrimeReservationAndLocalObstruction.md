# Prime reservation and the finite-prefix obstruction

Written proof candidates, 2026-12-06. The corresponding Lean lemmas are
in Finite.lean; verify exact-head CI before claiming certification.

## Exact reduction for the proper component

A prime p<n is reserved if p divides n and the initial offset zero is
included, or the residue r=n mod p is positive and n-r has no prime
divisor <=r. The latter is exactly the event of being used by a rough
positive translate: a rough offset sharing p must be <p and congruent
to n mod p, so must be r.

Every nonreserved p<n is used by some selected proper translate:
apply the prime-used lemma to p; no rough translate or initial zero
can use it. Conversely every prime factor of a proper selected
translate is nonreserved, by pairwise coprimality and the forced
rough lemma. The proper selected translates therefore partition
the set of nonreserved primes (each block consists of the distinct
prime factors of one translate). Each nonreserved prime belongs to
exactly one block. In particular the proper part is empty iff all
primes below n are reserved. This removes greedy history from
the exact-zero test; it does not determine the weights of the blocks.

For the no-zero convention a composite n has a prime divisor p<n,
and r=0 so p is nonreserved. Thus exact-zero n must be 1 or prime.
This is an additional elementary screening rule.

## A sharp finite-prefix obstruction for the original full question

For D>=2 and n>D, consider the sum of reciprocal selected positive
offsets <=D, NOT the full truncated sum through n-1.

* Including initial zero: n divisible by every prime <=D forces
  every offset 2<=d<=D to be rejected. Choose p|d prime; it divides
  n and n-d. Offset 1 is always selected. The prefix sum is exactly 1.
* Excluding initial zero: n-1 divisible by every prime <=D forces
  every offset 3<=d<=D to be rejected. Choose p|d-1 prime; it divides
  n-1 and n-d. Offset 1 is selected by rough forcing, and offset 2
  is selected because the only earlier offset is 1, with consecutive
  translates coprime. The prefix sum is exactly 3/2.

These are the minimum possible prefix weights, attained on infinite
arithmetic progressions for each fixed D. In both cases the positive
selected offsets in the prefix are rough, so the proper prefix is zero.
For the no-zero case offset 2 is rough because 2|n-1 and hence n-2 is odd.
These examples are genuine local obstructions: no proof of the full
pointwise divergence can rely on a fixed finite prefix whose lower
bound increases without limit as D increases. It must use the relation
between the input n and the growing cutoff. This does not disprove full
truncated divergence, since the tail can compensate.

## Second-moment pair count

For h consecutive progression indices and a>=1, let k=floor((h-1)/a).
The exact number of ordered distinct pairs with difference divisible by
a is 2 sum_{j=1}^k (h-aj)=k(2h-a(k+1)). With r=h-ak>=1,

    h(h-1)-ak(2h-a(k+1))=ak(a-1)+r(r-1)>=0.

This proves the bound h(h-1)/a used in NoAtomAtZero.md. The algebraic
inequality is isolated in Lean as triangular_pair_bound. The exact
finite pair enumeration, CRT product counts and divisor expansion
still require formalization.

## Scope

The full and rough-only pointwise divergence questions remain open
here. The previously verified source-version nondivergence and
Mathlib-only limsup proofs are separate. No novelty or registration
claim.
