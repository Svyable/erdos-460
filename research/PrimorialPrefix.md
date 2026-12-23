# Erdős #460 — an exact primorial-prefix dichotomy

**Status:** unconditional finite Lean theorems, *not* a resolution of the pointwise
Erdős #460 divergence problem. No priority claim, external submission, or merge.

## Exact hypothesis ledger

Source is `research/AcquisitionFixedPoint.lean` on main at
`845af1dce4134112504e8f0458cb1a33a0131ea5` (Lean 4.36.0).
The **anchored** scan is `Acquisition.Greedy n S`, which selects offset zero.
The second scan is defined independently by `BareGreedy n S`, which never
selects zero and tests only previously selected positive offsets. Both
canonical scans are well-founded recursive predicates; the anchored one is
`Acquisition.selected`, the bare one `PrimorialPrefix.bareSelected`.

Let `PrimeWheel n D := ∀ p, Prime p → p ≤ D → p ∣ n`.
Under `D<n`, the proven target statements are:

* **Anchored:** `0<a → a≤D → (selected n a ↔ a=1)`.
* **Bare:** `a≤D → (bareSelected n a ↔ a=1 ∨ Prime a)`.
* **Cofinal obstruction:** for any `D,M`, there is an *actual*
  `n>M` with `D<n` and the anchored statement through `D`.
  The witness is `n = wheelFactorial (D+1) * (M+1)`.
  There is no hypothesis about an arbitrary or freely chosen assignment
  of prime blockers: the theorem holds for the actual greedy history.

The proof of the bare prime case is even stronger than needed: an offset
`a=p` with `p` prime and `p≤D` is coprime with the translated mark
of **every** smaller positive offset `b`, regardless of selection.
Any shared prime `q` would divide `p-b`, hence `q<p`, but by the wheel
would also divide `p`, impossible. Composite `a≥2` are excluded from
the bare scan because their smaller prime divisor has already been selected.
For the anchored scan, every `a≥2` is blocked directly by offset 0.

## What the bridge proves—and what it does not

This certifies a sharp finite split between including and omitting
the zero anchor. It also shows why a uniformly positive cost in any
**fixed initial window** is impossible for the anchored convention:
the window can be empty except for offset 1 at arbitrarily large endpoints.
The construction does **not** imply the full reciprocal cost is bounded,
since offsets `a>D` remain entirely uncontrolled.

The pointwise missing bridge is an actual **same-endpoint tail estimate**
outside the maximal initial prime wheel. Neither arbitrary prime blocker
graphs nor an averaged lower bound supplies that estimate. To settle #460,
one must prove growth for every sufficiently large endpoint *after* its
anchor-dead zone, or construct a cofinal sequence with a bounded **full**
reciprocal cost. Only the finite structural side is certified here.

## Falsifiers and controls

At `n=210,D=7` the exact anchored prefix is `[1]`, while the bare
prefix is `[1,2,3,5,7]`. The independent integer-gcd checker tests both
conventions on hundreds of explicit factorial-wheel endpoints and other
primorial examples. Removing the wheel breaks the anchored assertion
(`n=7,D=5`, offset 2 is selected) and the bare prime assertion
(`n=11,D=7`, offset 3 is rejected). The strict `D<n` matters.

## Verification / reproducibility

```sh
bash research/check-primorial-prefix.sh
```

A fresh temporary Lean source closure compiles `AcquisitionFixedPoint.lean`
followed by `PrimorialPrefix.lean` under `-DwarningAsError=true`;
`leanchecker` replays both `.olean` files, and 15 named
`#print axioms` certificates must contain only
`propext`, `Classical.choice`, `Quot.sound`.
The checker runs in normal and Python `-O` mode and does not rely on
assert statements. A dedicated exact-head CI workflow is included.
This is scoped Lean core compilation, not a full Mathlib/Lake build.
