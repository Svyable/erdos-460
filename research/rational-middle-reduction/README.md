# Core Lean certification: multiplicative deadline supply -> exact harmonic divergence

Parent: `3e5eeef5516f3fb3ebe43537c4500741a716c407`.
Isolated branch: `research/rational-middle-reduction-20261212`.
Lean 4.36.0, with no Mathlib or external axioms.

## A genuine reduction in the correct logical direction

The prior `primorial_multiple_certified_middle_mass` theorem delivered an
inequality in **integer floor-scaled costs**:

    sum_(p,b) floor(K/b) ≤ R * scaledWeight(K, Middle(n,Y))

for any n divisible by P(Y), any list of pairwise-coprime
factors with certified deadlines and p not dividing n-1, and
n < Q^(R+1), p≥Q>0.

This commit certifies the missing conversion to the **exact Rat**
`CausalCut.weight`, not a floating-point approximation:

    scaledWeight(K,xs) ≤ K * weight(xs)

after casting the integer scaledWeight into Rat. The proof checks
each floor `floor(K/a) ≤ K/a`, sums the positive rational
inequalities, and handles the zero-offset term explicitly.

It also certifies

    weight(xs.filter f) ≤ weight(xs).

In particular, `weight(Middle(n,Y)) ≤ weight(Anchored(n))`
for every n,Y. This is the necessary final monotonicity step
for the all-n implication.

Two explicit, **unproved** quantitative supply predicates make the
remaining analytic obligations reviewable:

* `PrimorialDeadlineSupplyDiverges`: for every rational C, at
  all sufficiently large exact primorials P(Y), find an actual
  certified deadline family, height threshold Q and multiplicity R
  whose integer-scaled charge exceeds `C * R * K`.
* `FullInputDeadlineSupplyDiverges`: the corresponding condition
  for ALL sufficiently large n, with a cutoff Y≥1 such that P(Y)|n.
  This does not restrict n to primorials: Lean verifies P(1)=1,
  so Y=1 is available for all n.

The following correct-direction implications are Lean-certified
with standard axioms only:

    deadline_supply_implies_middle_divergence:
      PrimorialDeadlineSupplyDiverges
        -> PrimorialMiddleDiverges CausalCut.primorial

    full_deadline_supply_implies_divergence:
      FullInputDeadlineSupplyDiverges
        -> CausalCut.Diverges

The all-n target CausalCut.Diverges is precisely the earlier
**anchored offset harmonic divergence specification** in Cut.lean.
The separate shift/translation bridge to the source statement
of Erdős #460 has not been certified here.

## What this does NOT prove

The supply predicates themselves are not proved. In particular
nothing here proves that there are enough arithmetic deadlines
uniformly in Y or n, nor that their charges overcome R.
The finite primorial tests in prior commits are not an analytic
argument. Only the logical reduction and finite arithmetic
transport are certified.

These are sufficient conditions, not claimed equivalences, and
the implication directions are intentional.

## Reproduce

    bash research/rational-middle-reduction/check.sh
    python3 research/rational-middle-reduction/replay.py

Build recompiles every dependency into an isolated temporary
OLEan directory and uses `-DwarningAsError=true`.
`#print axioms` shows only Lean's standard `propext`,
`Classical.choice`, `Quot.sound`. Zero sorryAx/custom axioms.
The independent replay uses exact Python fractions and rejects -O.
