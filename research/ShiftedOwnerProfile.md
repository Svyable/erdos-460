# Shifted shared-owner determinant at the same endpoint

Status: written theorem and Lean candidate until the named exact-head audit
passes. No full Erdős #460 resolution or historical-priority claim.

This extends the equal-slot restriction of PR184, pinned at
90310ba5d7c5933b4a55b19ce65422b48b4917cb. Its OwnerProfile.lean is imported
unchanged (Git blob 38f63461ac707eb973dab39fa567548afcaed694).
The canonical AcquisitionFixedPoint and SeedRetirement ledger remains the
one from PR170 at deb2c3e28072df1039362bb48830a32bca002c7f.

## Exact finite theorem

Fix one endpoint n, its actual strict anchored greedy ledger tau, a selected
owner b<n, and distinct primes p<r. Assume b<tau(p). Let Q be a product of
DISTINCT primes q owned at b. For each q suppose there are valid slots
j_p(q),j_r(q), with positive cofactors, such that

    q | floor(n/p)-j_p(q),   q | floor(n/r)-j_r(q),
    j_p(q)-j_r(q) = delta

for ONE common signed difference delta throughout the bundle. Then

    Q < (1+|delta|) p r + b(r-p).                     (S)

In the Lean statement choose i=max(delta,0), j=max(-delta,0), and write
the slots as i+k(q), j+k(q). This includes different slots, both signs,
zero quotient gap and reversed quotient gap. Each prime is counted once.
The theorem only needs p to be unacquired at b; the applications in PR170
have the stronger condition that all relevant target rows are before
their target acquisitions.

For p,r in (P,2P], b<=2JP, slots in [0,J), and all shared q>=B,

    B^(number of labels) <= Q < 6 J P^2.             (D)

The candidate declaration same_owner_shifted_block_power_lt proves (D)
directly from the actual ledger. No prime-distribution, density, mean,
primorial or bounded-cost premise occurs in this finite theorem.

## Why there is no zero-determinant escape

Put t=floor(n/p), s=floor(n/r), a=n mod p, c=n mod r, M=n-b.
Every label in the bundle divides M and t-s-delta. Consequently Q divides

    D_delta = p c - r a + b(r-p) - p r delta.

Modulo p this is -r(n-b). If D_delta were zero, primality and p!=r would
give p | n-b. The actual selected-owner synchrony would then give
tau(p)=b, contradicting b<tau(p). Thus D_delta is a NONZERO integer.
The residue bounds 0<=a<p, 0<=c<r give

    |D_delta| < (1+|delta|)pr + b(r-p),

which proves (S). The core-only Lean proof represents the signed quotient
gap by both natural differences, and handles both orders explicitly;
it never silently drops a negative difference through Nat subtraction.

## Shift diversity is the next combinatorial restriction

Partition shared labels by their actual difference delta. If g differences
occur, all labels are >=B, and k is their total number, the distinct-prime
product bounds imply, in the dyadic setting,

    B^k < (6JP^2)^g                                 (g>0).

This last aggregation is a written consequence of the certified-per-group
target, not an additional Lean declaration. Thus a large shared bundle
must occupy sufficiently many slot differences. There are at most 2J-1
differences in a length-J slot window.

This alone does NOT bound aggregate weighted reuse. A single label can
still appear for many target primes; different pairs may use different
shift classes. The outstanding implication remains an o(log n) bound on
the actual weighted owner-cut deficit, or an equivalent sufficiently
small fractional excess, at the SAME hypothetical bounded-FULL-cost
endpoints. No global assignment is produced here.

## Controls and independent replay

The Python checker constructs complete strict anchored histories by gcd
comparisons, independently of the acquisition definitions. On n=2..600
it checks 380,911 actual shared-owner profiles, including 242,950 nonzero
shifts, 16,604 multiple-label bundles and 7,248 shifted multiple-label
bundles; 191,327 meet the stated dyadic envelope. An independently executed
JavaScript port gives the same counts. These finite controls do not prove
an asymptotic estimate.

- Positive actual delayed bundle: n=61, b=1, p=11, r=13. Label2 uses slots
  (1,0), label3 uses (2,1), so delta=1 and Q=6<288. The target acquisition
  times are 50 and 48. Additional actual rows give forward, reverse and
  zero quotient-gap controls.
- Mixed-shift falsifier: n=463,b=1,p=13,r=17. Labels2,3,7,11 have valid
  pairs (1,1),(2,0),(0,6),(2,5). Their product462 exceeds the old
  zero-shift envelope225. It is invalid to pool those differences.
- Stronger pooling falsifier: n=2311,b=1,p=13,r=17,J=4. Actual owner1
  labels2,3,5,7,11 have slot pairs (1,1),(0,0),(2,0),(2,2),(1,3).
  All hits precede target acquisition times62 and84. Their product2310
  exceeds even Jpr+b(r-p)=888. The shift classes0,2,-2 each obey their
  own bound. This is a finite control, not a rough-row asymptotic falsifier.
- Removing target lateness allows zero determinant at n=43,b=1,p=2,r=3.
- Repeating a prime does not justify product divisibility: 2|462 but
  4 does not divide462.
- Kernel controls are included for the nonzero shift, mixed-shift
  arithmetic and target-lateness failure.

Reproduce:

    bash research/check-shifted-owner-profile.sh

The dedicated workflow checks the exact PR head, compiles all four modules
on Lean4.36.0 with warnings fatal, rejects admitted-proof tokens/new
axioms, audits all thirteen named extension declarations against
propext/Classical.choice/Quot.sound, and runs Python normally and with -O.
The imported donor's named reports are checked independently as well.
The compiler result, not the existence of the source or this note, sets
the proof status.

## Analytic dependency ledger

The preceding far-label retirement and parent rough-row supply remain
written analytic arguments. In the parent's sieve argument, a fixed sieve
level alone does not produce a relative o(1). The appropriate quantifier
order is: for each error tolerance epsilon, choose a fixed level
s0(epsilon), then take n sufficiently large with all polynomial-modulus
and discrepancy constants fixed, and finally let epsilon decrease.
This clarifies a required uniformity check; it does not formalize the
sieve argument or transfer any analytic proof status into (S).

No merge, registry click, upstream or external submission is requested.
