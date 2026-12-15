# Same-owner profile determinant for Erdős #460

**Scope:** a finite arithmetic restriction on actual cross-prime reuse at one
endpoint. Full divergence and the weighted excess estimate remain open.
No priority, merge, Palomar or upstream submission claim.

Parent: PR #170, `research/460-all-endpoint-seed-retirement`, commit
`deb2c3e28072df1039362bb48830a32bca002c7f`. The imported
`AcquisitionFixedPoint.lean` and `SeedRetirement.lean` are unchanged.
This branch uses their exact anchored ledger and strict positive offsets.
The analytic candidate supply in #170 remains a written input; no analytic
status transfers to this proof.

## Exact theorem

Fix one endpoint n and an actual selected owner b<n. Let p<r be distinct
target primes, with p still unacquired at b. Let Q be any positive integer
dividing both n-b and floor(n/p)-floor(n/r). Then

    Q < p r + b(r-p).

In particular Q can be the gcd of these two numbers. If distinct actual
blocker primes q_1,...,q_k are all owned at b and each supports the SAME
slot j_i for both targets,

    q_i | floor(n/p)-j_i,
    q_i | floor(n/r)-j_i,    0 <= j_i < floor(n/r),

their product obeys the same strict bound. If q_i >= B, then

    B^k < p r + b(r-p).

For a common dyadic target block P<p<r<=2P and b<=2JP,

    B^k < (4+2J) P^2.

This is an actual owner and same-endpoint restriction, not a bound on a
hypothetical graph with arbitrary labels. The theorem requires identical
slot indices for a common blocker across the two targets. It places no
bound on reuse when their profiles differ.

## Mechanism

Put t=floor(n/p), s=floor(n/r), a=n mod p and c=n mod r. Then

    pr(t-s) + ra = (r-p)(n-b) + pc + b(r-p).

Both pr(t-s) and (r-p)(n-b) vanish modulo Q. Consequently
A=pc+b(r-p) and B0=ra are equal modulo Q. Each is nonnegative and strictly
below pr+b(r-p). If Q reached that bound, A=B0. The identity would then
give p | r(n-b); distinct primality forces p | n-b. Actual acquisition at b
would acquire p there, contradicting its later deadline.

Equivalently Q divides the nonzero small determinant
p(c-b)-r(a-b). The natural-number proof avoids signed subtraction and
covers b>a and b>c without an extra assumption.

## Falsifiers and controls

- Actual positive fixture n=43, b=1, p=11, r=13. Labels 2 and 3 use common
  slots 1 and 0, respectively. All four candidate rows precede actual
  acquisition of the target primes. Their product is 6<145.
- Removing the common-slot condition is false even on actual histories:
  n=463, b=1, p=13, r=17, labels 2,3,7,11 have product 462, while the
  proposed envelope is 225. Slot profiles are (1,2,0,2) and (1,0,6,5).
  Every listed cofactor is positive and every row precedes target
  acquisition. These are all legal blockers, not a one-label-per-slot
  assignment.
- Removing the late-target condition loses strictness: n=43, b=1,
  p=2, r=3 gives gcd(42,21-14)=7=2*3+(3-2). Prime 2 is already owned at 1.
- Repeated labels are not distinct factors: eight copies of label 2
  in the positive fixture would spuriously claim modulus 256>145.
- Endpoint 44 destroys the owner-1 bundle {2,3}; finite checks do not
  infer stability from the adjacent endpoint.

The checker independently scans the actual gcd rule, then reconstructs
prime owners. It checks the general modulus inequality and the product
transport, plus these controls, in normal and optimized Python.

## Exact remaining wall

At fixed n, this prevents a large common bundle from supporting two target
primes with identical slot profiles. To close #170, it would still be
necessary to control how many DIFFERENT profiles and owner bundles occur,
and convert that control to the same-endpoint row tariffs

    sum_b (C_b^sigma(n) - log(n)/(sqrt(log log n)*b))_+ = o(log n)

on every unbounded sequence with bounded whole selected weight. Neither
this global weighted estimate nor the written analytic supply in #170 is
certified here. Varying profiles can evade the new collision bound.
Density-one results cannot replace these quantifiers.

Comparison scope: #155's quadratic owner energy, #164's rectangular
capacity wall, #170's seed retirement and #171's quarter-rough pair
collisions were inspected. The present theorem bounds a common
same-slot coowner modulus for target primes in #170's quotient windows.
It is elementary determinant arithmetic, not a claim of a new general
optimization theorem. A literature-wide novelty audit is unfinished.

## Verification

Required: exact-head Lean 4.36.0 warning-as-error build of the three core
modules, 15 named axiom reports, standard foundational axioms only,
a separate leanchecker replay, and both exact Python modes.

    bash research/check-owner-profile.sh

After the interrupted executor recovered, the complete script passed
locally on Lean 4.36.0, commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`: all three modules compiled with
warnings treated as errors; all 15 named new declarations and the imported
audit reports used only standard foundational axioms; the separate
`leanchecker` process replayed `OwnerProfile`; both Python modes passed
1,289,492 actual common-modulus checks, 40,921 shared profiles and 2,905
multiple-label profiles, plus the controls above. The script ended with
`OWNER_PROFILE_EXIT=0`.

Checked source blobs: `AcquisitionFixedPoint.lean`
`8f72fe48981c6466fd41659726ad9fea33f56ea1`, `SeedRetirement.lean`
`9d75bc4bc9282acefff5fa243ea87c29263f85be`, and `OwnerProfile.lean`
`38f63461ac707eb973dab39fa567548afcaed694`. The new module's SHA-256 is
`5740e85e693dc9ef820fe2cb5b73867271390000b0121bce0dc54c4d805f36df`.

The first attempt exposed two unspecified implicit parameters and one
unused simplifier argument. Those errors were repaired before this
successful replay. The kernel-checker launcher also needed the selected
toolchain's binary directory on PATH. The final script checks the compiler
version and supports an explicit local binary through `OWNER_PROFILE_LEAN`.

This is a scoped, local, independently launched kernel replay, not an
independent human referee certificate. Exact-head CI is a separate gate;
pending CI is not green. No full Lake build is claimed or needed: the new
dependency closure imports only Lean Init and the two finite parent
modules. Check the exact head and job result before promotion.
