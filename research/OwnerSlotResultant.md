# Arbitrary-slot owner determinant product

Date: December 12, 2026. AI-assisted research with Sven Hardy Benson.
Pinned parent: Svyable/erdos-460 PR #184 at
90310ba5d7c5933b4a55b19ce65422b48b4917cb.

## THEOREM

Work on one actual strict anchored acquisition ledger. Let b be selected,
p<r be primes, and b<tau(p). For J>=1, let Q be a finite set of distinct
prime labels all actually owned at b. For each q in Q choose separate
slots j(q), k(q) in {0,...,J-1}, with

    j(q) < floor(n/p),  k(q) < floor(n/r),
    q | floor(n/p)-j(q),  q | floor(n/r)-k(q).

Then, putting

    Delta(t) = pr(floor(n/p)-floor(n/r)-t) - (r-p)(n-b),

all 2J-1 integers Delta(t), 1-J<=t<=J-1, are nonzero, and

    product(q in Q) q | product(1-J<=t<=J-1) |Delta(t)|,
    product(q in Q) q < (Jpr+b(r-p))^(2J-1).

If every q>=B, the source also proves

    B^|Q| < (Jpr+b(r-p))^(2J-1).

The formal source expresses |Delta| as a sum of two truncated natural
differences. The actual-ledger wrappers establish q|n-b and p not dividing
n-b from the parent definitions. These are not assumed analytic inputs.

The hypotheses do not demand that the selected owner-to-row incidents be
chronological: the arithmetic bound holds under the weaker incidence
conditions above, and therefore applies to chronological legal blockers
as a special case. No injectivity from labels to owners is assumed.

## Why the proof works

The cofactor divisibilities and q|n-b imply q|Delta(j-k).
If Delta(t)=0, reducing modulo p forces p|r(n-b), hence p|n-b.
That contradicts target p's strict acquisition lateness.

For remainders s_p=n mod p, s_r=n mod r,

    Delta(t) = b(r-p)-r*s_p+p*s_r-pr*t.

For |t|<J, its absolute value is smaller than Jpr+b(r-p).
Equal translation of both slots cancels, so only the 2J-1 signed
differences are needed, rather than J^2 ordered slot pairs. Distinct
primality combines the separate divisibilities into the product.

The exact divisor statement is stronger than its numerical envelope.
The product may include repeated numerical factor values; only the
blocker labels must be distinct.

## Relation to prior work

PR #184 proves a single-determinant bound under equal slots for each
common label. This extension admits different slots and pays an explicit
2J-1 exponent. It retains the target-lateness and label-distinctness
requirements. It does not inherit the parent's proof status.

The proper-weight limiting law and centered CRT fluctuation directions
from the preceding matrix are already present in this repository's
December 6 notes. They are not claimed as new results here.

This finite extension has not received a complete external priority
review. No mathematical priority or registry novelty is claimed.

## FALSIFIERS

1. At the actual endpoint n=463, owner b=1 holds 2,3,7,11. With p=13,r=17
   the slot lists are [1,2,0,2] and [1,0,6,5]. Their product 462 exceeds
   the old equal-slot envelope 225. The new J=7 resultant covers it.
2. At n=43,b=1,p=2,r=3, the determinant at t=0 is zero because p is
   already acquired. Target lateness cannot be discarded.
3. At n=29,b=1,p=11,r=13, label 2 is genuine, but repeating it eight
   times gives 256, which does not divide the single factor 56.
4. At the same n=29, slots 3 and 4 are outside the two positive cofactor
   ranges. Truncating both to zero makes fake divisibility predicates;
   the corresponding signed determinant 87 is odd.
5. J=0 has an empty product of 1 and permits no strict numerical bound.
   Empty label sets are valid when J>=1.

Adjacent endpoint perturbations recompute the entire gcd history.

## Verification ledger

The 22 original proof bodies compiled locally using Lean 4.36.0 with
-DwarningAsError=true before the executor disconnected. This is a local
source receipt, not an exact final-commit CI receipt. A proposed stronger
absolute-difference-only interface was deliberately excluded because its
interrupted build had no completion receipt.

An independent gcd-based checker run before disconnection examined
323 endpoints, 106696 common-owner profiles, 130291 label incidences,
76712 unequal-slot incidences and 21428 multi-label profiles. The final
checker conservatively uses the enclosing initial slot range for windows
with positive start, and adds the out-of-range cofactor control. Those
final edits require their own replay.

Run the complete exact-head gate:

    bash research/check-owner-slot-resultant.sh

An installed compiler can be selected by OWNER_SLOT_LEAN_BIN. The gate
checks version 4.36.0, rebuilds the four-module dependency closure with
warnings fatal, rejects admissions and extra axioms, requires all 22
named axiom reports (allowing axiom-free reports), verifies four negative
audit controls, replays leanchecker, and runs Python normally and with -O.

The dedicated workflow checks out github.event.pull_request.head.sha,
not the synthetic merge commit. Do not claim remote CI success or
exact-head local certification until those receipts are observed.

## EXACT WALL

The bound restricts how many distinct blockers can serve two target
profiles at one owner. It still permits heavy reuse of a single blocker,
and its exponent grows with J. No uniform weighted Hall deficiency
estimate on bounded-complete-cost endpoints follows yet.

The missing pointwise implication remains a bound on the total actual
residual owner-cut excess at the same n, strong enough to contradict
bounded full strict reciprocal weight. Neither a divergent lower bound
nor a bounded complete-cost sequence is constructed here.

Keep draft. No merge, external submission, Palomar action, or full
Erdos #460 resolution is authorized by this result.
