# Arbitrary slot differences in an actual owner bundle

## Scope and exact statements

This is a finite extension of PR #184, pinned at
90310ba5d7c5933b4a55b19ce65422b48b4917cb. The actual acquisition ledger and
the endpoint n are unchanged. No analytic supply theorem, bounded-cost
exclusion, global weighted excess estimate, or historical priority is
claimed. The new Lean module compiled locally on Lean 4.36.0 with warnings fatal
and all 20 named transitive axiom reports standard-only. The proof source
blob is f08ff2cc4f9c9af8093972b200f54395ecade553. This result was established
for the new module and is not inherited from its parent. See the recorded
local receipt in ProfileDiagonals.audit.txt. Remote exact-head CI and the
complete separate replay gate are tracked independently.

Fix an actual selected owner b<n and distinct primes p<r, with
b<tau(p). Let Q be the product of distinct prime labels q owned at b.
For each q choose slots i_q,j_q with positive cofactors

    q | floor(n/p)-i_q,  q | floor(n/r)-j_q.

The two slots may differ for every label. Put

    K=pr,  Delta=r-p,
    E0=p(n mod r)-r(n mod p)+b Delta,
    E_h=E0-Kh.

Every label q divides E_(i_q-j_q). Every E_h is nonzero.
If the slots lie in [0,J), then

    0 < |E_(i_q-j_q)| < Jpr+b(r-p).

If H is any finite collection covering the occupied slot differences,
represented by pairs (u,v) with i_q+v=j_q+u and u,v<J, then

    Q | product_(u,v in H) |E0-pr(u-v)|,
    Q <= (Jpr+b(r-p)-1)^|H|.

The non-strict inequality includes the empty collection correctly.
For nonempty H it implies Q < (Jpr+b(r-p))^|H|. Repeated diagonals in
H are harmless but weaken the bound; labels in Q must remain distinct.

A canonical list contains the 2J-1 possible differences:
(0,0),...,(J-1,0),(0,1),...,(0,J-1). The full-window corollary is

    Q <= (Jpr+b(r-p)-1)^(2J-1).

The exponent and subtraction are natural-number operations. At J=0
the hypotheses force an empty label list, and the theorem remains valid.
If every label is at least B, replace Q on the left by B^(number of labels).

The Lean conclusions use the actual Ledger, actual Fresh owner, prime
predicates, strict target acquisition, and actual quotient cofactors.
There is no equal-slot premise hidden in the transport.

## Proof

The division identities give

    E0 = pr(floor(n/p)-floor(n/r)) - (r-p)(n-b).

A shared blocker q divides n-b, and its cofactor congruences give
floor(n/p)-floor(n/r) congruent to i_q-j_q modulo q. Hence q divides
E_(i_q-j_q).

If E_h vanished, reduction modulo p would imply p divides r(n-b).
Since p and r are distinct primes, p would divide n-b. The actual owner
at b would therefore acquire p at b, contradicting b<tau(p). This proves
nonvanishing for every integer h, not only an occupied difference.

For h=i-j with i,j<J, write E_h as the difference of the nonnegative sides

    p(n mod r)+b(r-p)+pr*j
    r(n mod p)+pr*i.

Both are below Jpr+b(r-p). Their nonzero absolute difference has the same
strict bound. In the formal proof, an equivalent normalized pair (u,v)
records the slot difference and natural-number distance avoids signed
divisibility casts.

Distinct prime divisors combine into a divisor of the resultant product,
even when different primes divide different factors. All factors are
positive, so divisibility gives an ordinary size inequality. Bound each
integer factor by Jpr+b(r-p)-1 and multiply. This is an elementary
resultant argument; no general resultant library or unproved analytic
lemma is imported.

## Why the extension matters, and its limit

PR #184 bounds a common bundle only when each label uses the same slot
at both targets. Its actual n=463 example shows that dropping that
condition invalidates its old envelope. The present theorem keeps all
the different slot differences and pays an explicit factor for each
occupied diagonal.

The elementary bound Q|n-b already gives Q<=n-b. The new bound improves
that only when

    |H| log(Jpr+b(r-p)) < log(n-b).

For the high blocks in #170, log of the envelope is about
2u+O(log X), with X=log n and u=log P. Near u=X/3 even two diagonals
can make the resultant cap weaker than the owner-mark bound. The
middle-label count derived from it can exceed the number of supplied
rough slots.

Most critically, the theorem bounds DISTINCT common labels. It does not
bound how often one prime label pays for different rows. It therefore
does not prove

    sum_b (C_b^sigma(n)-X/(sqrt(log X)*b))_+ = o(X)

on every unbounded sequence with bounded full selected reciprocal cost.
That same-endpoint weighted estimate remains open. The written sieve
supply in #170 remains a separate input with its own verification burden.

## Controls and independent finite replay

At n=463,b=1,p=13,r=17, the actual common labels and slots are:

| q | i | j | i-j | E_(i-j) |
|---|---|---|---|---|
| 2 | 1 | 1 | 0 | -80 |
| 3 | 2 | 0 | 2 | -522 |
| 7 | 0 | 6 | -6 | 1246 |
| 11 | 2 | 5 | -3 | 583 |

Their product is 462, exceeding the old envelope 225. It divides
80*522*1246*583=30335215680. With J=7 the new factor envelope is 1551.
The seven distinct target-slot rows have complete actual owner
neighborhood {1}; their ordinary reciprocal row mass is 103/221.
These are finite unnormalized control weights, not the high-block
asymptotic weights.

At n=43,b=1,p=2,r=3, p is already acquired and E0=0.
This demonstrates the need for target freshness. Repeating label 2
cannot be treated as independent prime factors. Empty labels have
product one and cannot satisfy a strict bound with exponent zero.
Adjacent-endpoint perturbations must reconstruct the actual schedule.

The standalone Node checker has no dependencies or network calls.
It compares full direct-gcd histories with independently constructed
factor-owner histories for n=2,...,500, then checks each label's least
supported slot below eight. It is not an exhaustive search over every
slot assignment. Exact serialized-checker execution in code mode passed:

- 499 full endpoints;
- 44337 actual two-target configurations;
- 53172 label incidences;
- 8021 multiple-label configurations;
- 6091 multiple occupied diagonals;
- 1028 strict improvements on the trivial owner-mark cap;
- 24282 unique-diagonal checks for labels exceeding 2J-2 and distinct
  from both targets.

The optional unique-diagonal test requires q distinct from BOTH p and r;
it is not silently inferred from freshness of p alone.

## Verification gate

Run:

    bash research/check-profile-diagonals.sh

The gate uses Lean 4.36.0 with warnings fatal, compiles the exact
four-module dependency closure, requires exactly 20 named new axiom
reports, rejects admissions and added axioms, and allows only propext,
Classical.choice and Quot.sound. It also launches a separate leanchecker
process and runs the independent Node checker. For an existing local
toolchain, set PROFILE_DIAGONALS_LEAN to its absolute lean binary.

Current evidence: the new module and its exact parent dependency closure
compiled locally with warnings fatal; the 20 target reports use only
standard axioms. A detached checkout of proof commit
91086a9f38ab826a6174c10303bc2c4e1e6f4596 matched the source blob and ran
the committed Node checker with exit 0. The recorded receipt distinguishes
this successful build from interrupted or timed-out attempts. A complete
second fresh compile, standalone leanchecker replay, and remote exact-head
CI were still pending at the receipt update; none is claimed green.
No merge, registry click, or external submission occurred.
