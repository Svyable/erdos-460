# Rough-cofactor forced deadlines: exact strict-middle transfer

Pinned parent: `3422ce432830d5ce1207fafcc5a3ff27226da00f`.
Isolated branch: `research/rough-cofactor-supply-20261212`.
Core Lean 4.36.0, no Mathlib or axiom additions.

## The certified arithmetic bridge

For n>b, an atomic factor p (all divisors >=2 of p equal p),
and a cofactor q satisfying n-b=pq, suppose q has *no divisor*
2<=g<=b. Then every nontrivial divisor g<=b of n-b is
divisible by p. This is proved in
`atomic_rough_small_divisor` using
gcd(g,q)=1 and Euclid's lemma.

Thus p is necessarily acquired by the anchored greedy process
no later than b (unless already anchor-owned, explicitly excluded
by the certificate). `rough_product_mass` packages this into
the previous aggregate multiplicative-capacity theorem.

The key NEW middle-band localization is unconditional for ANY n:
if p|n-c with 0<=c<n, then (n mod p)=(c mod p).
Therefore n%p>Y implies every possible owner c satisfies c>Y.
If the acquisition deadline b obeys b*b<n, any owner c<=b obeys
c*c<n. Hence every such certificate forces an actual owner in

    Middle(n,Y) = {c in Anchored(n): Y<c and c*c<n}.

Lean-certified results in `Middle.lean`:
- residue_excludes_early_owner
- certified_middle_owner (no cofactor assumption)
- rough_product_middle_owner
- witnessed_deadline_mass (finite multi-fiber transport)
- certified_middle_mass (arbitrary certified deadlines)
- rough_product_middle_mass (explicit arithmetic input).

For any list of PAIRWISE COPRIME factors (p,b) with the above
certificate, p>=Q>0, n%p>Y, b*b<n, and n<Q^(R+1), the last theorem
certifies exactly

   sum_(p,b) floor(K/b)
     <= R * scaledWeight(K, Middle(n,Y)).

No greedy ownership map, sieve estimate, primorial-specific
hypothesis, or real-number approximation appears in the theorem.
The *bound* is unconditional; the *supply* of suitable claims
remains unproved at the scale needed to resolve #460.

The arithmetic source includes semiprimes with a large cofactor
but does not require q to be prime. It also includes fully rough
translates with p>b. The genuinely new case is p<=b, where an
offset can be blocked but still forces the earlier acquisition
of p. The modulus criterion excludes ownership before Y without
assuming that all 2..Y are absent from the greedy set.

## Independent adversarial replay

`replay.py` factors all translates n-b through D=floor(sqrt(n-1))
for the EXACT primorial anchors Y in {5,7,11,13,17,19,23}.
It constructs the anchored greedy owner map by independently
tracking prime factors, extracts the earliest valid (p,b) for
each prime, checks c>Y, c<=b and c*c<n, and checks all
scaled inequalities at six Q thresholds.

At Y=23, n=223092870 and D=14936:
* 1,289 accepted middle offsets,
* 1,476 distinct deadline primes with arithmetic residue exclusion,
* 356 have p<=b, so they are not merely a restatement of the
  forced-rough-offset criterion,
* with Q=14937 and R=1, 938 claims contribute 43,582,059,867
  scaled units versus actual middle cost 59,840,786,178 units,
  for K=2^36. This is a finite check only.

For Y=11, both p=29 and p=79 have deadline b=19:
n-b=2291=29*79. These two cofactor certificates can share
the actual owner c=19. Thus global multiplicity compensation
remains necessary.

## Sharp outstanding lemma

For exact primorial n=P(Y), find Q(Y), R(Y), and pairwise
coprime certified arithmetic claims satisfying the hypotheses
with enough weighted reciprocal mass, after the R-loss,
to force an unbounded middle sum. One sufficient target is
a uniform-in-Y choice of nonzero K and claims for which

    [sum floor(K/b)] / [R*K] -> infinity.

This requires a further translation from integer floors
to the exact rational middle weight; that asymptotic
reduction is NOT Lean-certified here. Primorial-only
middle divergence would still not establish full all-n
Erdos 460 without an additional correct-direction reduction.

## Reproducibility

From repository root:

    bash research/rough-cofactor-supply/check.sh
    python3 research/rough-cofactor-supply/replay.py

The Lean script rebuilds dependencies in a fresh temporary
OLEan directory with warnings as errors, deletes it on exit
and reports #print axioms. Only Lean's standard
propext, Quot.sound and Classical.choice occur.
No sorryAx, sorry, or custom axiom is used.
Do not use Python -O: the replay explicitly refuses to
run when assertions have been stripped.
