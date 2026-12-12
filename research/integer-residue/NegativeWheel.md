# Negative residues with a fixed finite exception set

Base: 9cc0f3fa8e1ccd207ad443c5b6f42fa033b33072, the existing integer-residue
branch. Its README explicitly left the negative finite-exception generalization
unclaimed. This work proves its written arithmetic owner mechanism and supplies
the separate transport needed for prime reciprocal divergence.

**Initial checkpoint status: WRITTEN proof and successful finite Python replay;
new Lean core awaiting a completed compile receipt.** The workspace repeatedly
disconnected during compilation. The actual imported AcquisitionFixedPoint
compiled on Lean 4.33.1, exit 0; that does not certify the extension.
A dedicated exact-head workflow is included. No full #460 resolution,
novelty priority, merge, or external submission is claimed.

## Exact owner theorem

Fix integers r>=1, M>=1. At an endpoint n>D assume

    gcd(n+r,M)=1,
    every prime q<=D with q not dividing M divides n+r.

For every prime p>max(r,M) with M*p<=D, its actual anchored greedy owner satisfies

    0<tau(p)<=M*p-r<n,
    tau(p)+r=k*p for some 1<=k<=M.

Different source primes have different owners. Hence every finite source set P
under these conditions satisfies

    (1/M) * sum_{p in P} 1/p
        <= sum_{p in P} 1/tau(p)
        <= W(n).

This uses the same actual endpoint throughout, including the zero anchor but
excluding its weight. It bounds the full strict cost without a density premise.

## Written proof

Put d=M*p-r>0. Since p>M, residue agreement gives p dividing n+r and thus n-d.
If a prime q<=d divides n-d, it cannot divide M: otherwise it divides both
n+r and M. Agreement gives q dividing n+r; subtraction gives q dividing
d+r=M*p, so q=p.

If d is selected it owns p. Otherwise any actual earlier selected blocker
shares a prime q with n-d. Such q divides the positive offset difference and
is at most d, so q=p. There is therefore a selected owner e<=d of p.
Subtracting n-e from n+r gives p dividing e+r. As 0<r<p, e is positive.
Writing e+r=k*p gives 1<=k<=M. If p,q share e, then i*p=j*q with i,j<=M,
so primality and p>j force p=q. Finally e<=M*p gives the reciprocal bound.

The same proof works for a restricted greedy scan with predicate F whenever
F(M*p-r) holds. It does not assume selection is monotone under restrictions.

## Threshold consequence and fixed finite exceptional sets

For any real C, classical prime reciprocal divergence gives finite P above
max(r,M) with sum 1/p>M*C. With D=M*max(P), every endpoint n>D satisfying
agreement has W(n)>C. The classical donor already appears in
IntegerResidueDivergence.lean via Mathlib.NumberTheory.SumPrimeReciprocals.
The real-sum bridge needs its separate proof and compile receipt.

For a fixed finite exceptional prime set E, even varying exceptional residues
can be handled by choosing at each endpoint

    M_n=product{q in E : q does not divide n+r}.

It is coprime to n+r, and every omitted exceptional prime already divides
n+r. Finitely many wheels occur, so taking the maximum of their thresholds
proves W(n) tends to infinity whenever residues eventually agree with -r
modulo every fixed prime outside E. This wheel normalization is written,
not included in the initial finite core.

## What the bridge certifies

The candidate core imports the actual AcquisitionFixedPoint model through
IntegerResidue and AnchorPerturbation. Seven audited declarations cover the
restricted unique-prime owner, negative-wheel owner, ordinary specialization,
factor injectivity, canonical owner, canonical-owner injection, and M=1.

Crossed hypotheses are actual greedy/restricted-greedy selection, exact prime
agreement, r>0, M>0, strict endpoint, and prime cutoff M*p<=D. Outputs are
positive selected owners and an injection. Real reciprocal summation and
divergence require the separate Mathlib module. Proof plans do not transfer
proof status.

## Tests and falsifiers

Independent normal Python replay passed: 8,958 scans/families, 8,412 eligible
prime owners, 534 restricted families, 4,486 unit-wheel checks, 907 nonempty
lower bounds, 7,085 sharp owners and six controls. The code compares literal
pairwise-gcd scans and prime-reservation scans on the same prefixes, and uses
exact Fraction arithmetic for reciprocal transport. Large fixtures are actual
endpoints n=t*product{q<=D:q not dividing M}-r, with gcd(t,M)=1 and n>D.
These finite checks do not certify asymptotics or Lean source.

- Sharp: n=104,r=1,M=2,D=10 gives tau(3)=5 and tau(5)=9.
- r=0: n=30,p=5 has owner zero.
- Missing agreement: n=4,r=1,M=1,D=3,p=2 has owner zero.
- Candidate-only cutoff: n=17,r=1,M=1,D=4 agrees at primes 2 and 3. For p=5,
  candidate 4 is selected but actual owner is 2. The prime needs its own cutoff.
- Coprimality is required by the particular candidate-uniqueness proof:
  n=209,r=1,M=2,p=5,D=10 gives candidate 9 and 2 divides 200. This does not
  refute the broader family theorem with wheel normalization.
- Without p>M, 3*2=2*3 defeats multiplier injection.

Reproduce the exact named audits and both normal/optimized Python:

    bash research/integer-residue/check-negative-wheel-core.sh

The script allows only propext, Classical.choice and Quot.sound and rejects
proof placeholders or a computation oracle.

## Remaining wall

This excludes a residue family. It does not prove every bounded-full-cost
sequence must approach a fixed negative integer residue outside finitely
many primes. General profinite limits, the centered 0/1 families, and PR170's
weighted residual owner cut remain open.
