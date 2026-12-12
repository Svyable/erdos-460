# Erdős #460: exact atomic causal ownership, prefix CRT replay and escape-band mass

Research branch: `research/prime-causal-crt-20261212`.
Parent: `98a817eeba1870f1508d96343e2f0a7872618770`.
Core Lean 4.36.0; no Mathlib or custom axioms.
This is an original **Lean formalization package** combining mechanisms,
not a claim of mathematical novelty/priority or a resolution of Erdős #460.

**Exact target:** `CausalCut.Diverges`, the anchored greedy
reciprocal weight for each endpoint n. This remains UNPROVED.
No change to anchor=0, strict 0<a<n, or quantifiers.

## Missing bridge 1: composite rejection divisor -> actual atomic owner

The former `ChronologicalCover.anchored_earlier_cover` certified
that a rejected offset b has some selected c<b with composite
collision divisor g>1, but it did not explicitly connect this
to prime-resource ownership, unique prime owners, or the offset gap.

`PrimeCausalCRT.anchored_atomic_witness` and
`rejected_atomic_owner` now certify ALL of the following for
each rejected 0<b<n, simultaneously and at the SAME endpoint n:

- A real selected owner c<b (not a future synthetic owner);
- An atomic (trial-division prime) p dividing n-b and n-c;
- The stronger spacing limit p≤b-c;
- For every other selected d, p∤n-d: its owner is unique.

The additional `positive_atomic_owner_of_unanchored_blocker`
isolates genuinely positive owner charges when all candidate
prime blockers are excluded from the zero anchor.

This closes the finite arithmetic link from causal rejection
to the unique-factor/product/spacing combinatorics. It does NOT
quantify how many rejections one owner may pay for.

## Missing bridge 2: congruence mod P(D) -> actual greedy decisions

`Periodic.lean` proves small atomic collision witnesses,
equivalence of every coprimality decision under endpoint
shifts M divisible by P(D), and equality of arbitrary increasing
greedy histories whose candidates lie in [1,D].

`ActualPrefix.lean` proves a distinct missing bridge:
the first D decisions in the *full anchored greedy run* equal
the actual first-D scan. Therefore

    P(D) | M, D<n, b≤D
    => (b in Anchored(n) ↔ b in Anchored(n+M)).

`PrefixCost.lean` upgrades this from indicators to the exact
rational truncated sum computed from FULL selected membership:

    prefixWeight(n,D) = prefixWeight(n+M,D).

The exact numerical pair n=4, m=6, D=2 simultaneously has
equal prefix reciprocal weight and DIFFERENT full reciprocal
weight. This is a Lean-certified falsifier of extrapolating
fixed-prefix periodicity to the entire deep tail.

`CRTClone.lean` strengthens the obstruction: for EVERY n>D,
every finite cutoff D and arbitrarily large height N, an
endpoint m≥N exists with the SAME complete greedy prefix and
the SAME exact truncated reciprocal sum. The construction is
m=n+N·P(D), with a Lean proof P(D)>0. This certifies why a
fixed cutoff alone cannot prove pointwise divergence or
construct a bounded FULL-weight subsequence.

## Missing bridge 3: forced first-escape primes -> aggregate weight

The written first-escape mechanism existed in
`research/PrimorialRigidity.md`. We now certify it in Lean,
using the prime-causal blocker theorem rather than assuming
independence or a probabilistic sieve.

For p≥3 and n≥2p, if every atomic r<p divides n, then
EVERY atomic q in [p,2p) not dividing n is selected in Anchored(n).
The key mechanism is that selected positive offsets are odd
at even anchors; therefore a shared odd prime r in an even
gap <2p must satisfy r<p, contradicting primality of q.

`BandMass.lean` additionally proves:
- `greedy_scan_nodup` and `anchored_nodup`;
- monotonicity of integer-scaled weights under arbitrary
  **duplicate-free** selected-subset inclusion;
- aggregate first-escape floor weight ≤ actual scaled greedy weight;
- exact Rat transfer of the same entire band contribution.

Thus the simultaneous band gives a genuine *sum* lower bound
rather than separately bounding one prime at a time.

This is finite first-escape supply only; it does NOT force
divergent mass at a growing sequence of scales.

## Adversarial finite replay

Reproduce with:

    bash research/prime-causal-crt/check.sh
    python3 research/prime-causal-crt/replay.py

Replay exhaustively checks n≤320 against actual ordered gcd
selection and all atomic rejection/unique-owner gap witnesses.
It cross-checks CRT-prefix invariance at n and n+k·P(D),
exact rational prefix costs, first-escape prime bands, and
scaled/rational aggregate costs for n≤500.
It includes the n=4 vs n=6 positive-prefix/negative-tail pair,
a shift not divisible by P(D), and the n=13 fresh-prime
blocked-candidate case. All arithmetic uses exact integers and
Python Fraction; no floats are used for verification.
The checker refuses Python -O (which disables assertions).

Lean clean build uses isolated temporary OLean dependencies and
`-DwarningAsError=true`; each theorem prints its axioms.
Only `propext`, `Classical.choice`, `Quot.sound` occur.
Zero `sorry`, `sorryAx`, `admit`, or custom `axiom`.

## Exact remaining implication (NOT proved)

Need a UNIFORM same-n lower bound on the harmonic mass of forced
selected or causally unavoidable offsets, across growing scales,
strong enough to defeat bounded adversarial owner schedules.

Our first-escape band bound alone does not imply divergence:
the least absent prime p can grow with n, and the reciprocal
mass in the single band [p,2p) may shrink. Likewise CRT
fixed-prefix cloning says nothing about the selected tail.
The product/spacing budget from the preceding branch is an
UPPER blocker capacity, not a positive lower-supply theorem.

Still open: force T(d²<n)→∞ for all large n, rule out
a bounded full-weight CRT sequence, or produce a valid exact
all-input supply certificate and apply
`full_deadline_supply_implies_divergence`. These proof
obligations must retain the SAME endpoint n and weights.
