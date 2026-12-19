# Future horizons and harmonic shift cost

This companion module uses the actual `Finite.lean` rough set and reciprocal
weight. It does not change the problem statement or import a conjecture.

* `union_eq_earliest`: the complete old-survivor sets are nested. A finite
  nonempty union is exactly the set at the minimum horizon.
  `weight_le_earliest` also bounds a union of partial certificates, without
  assuming any one of those certificates covers the complete earliest set.
* `shift_le_harmonic`: the old terms lose weight under a forward shift of
  length h; the newborn terms inject by age into 1,...,h. Thus the gain is
  at most H_h rather than h.
* `advance_can_lose`: at endpoint 3, translated integer 2 survives at shift 0
  but not at shift 1. Replacing the minimum by a later horizon is not sound.
* `harmonic_peak_closure`: finding peaks above C + H_h for every sufficiently
  large starting endpoint forces pointwise divergence. Finding the peaks
  is not proved here. In particular, allowing shift 0 makes the peak condition
  equivalent to pointwise divergence; the useful case is controlled positive
  shifts, with a separately proved peak bound.

To replay in a toolchain with the pinned Mathlib build available, compile the
repository's `Finite.lean` to an olean, put its directory on `LEAN_PATH`,
and run `lean -DwarningAsError=true research/future-union/FutureUnion.lean`.

Verified against the unmodified `Finite.lean` from `01ee4f8`, Lean 4.36.0,
and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The new module compiled
warnings-fatal and the six printed declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`. The dependency itself was compiled with
its existing lint warnings, not in warnings-fatal mode.
