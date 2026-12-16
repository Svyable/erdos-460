import PeriodVariance
import TauCeti.NumberTheory.Mertens

/-! # Erdős 460, Theorem B (density-one divergence) without hypotheses

`theoremB`: for either greedy convention and every real `T`, the set of `n` whose truncated
#460 sum `weight n (A n)` is at most `T` has natural density zero.

This combines
* `Erdos460.DensityOne.theoremB_of_mertens_var` (the periodic-minorant transfer, CRT mean formula
  and divergence of `∑ 1/(a log a)`, in `DensityOne.lean`),
* `Erdos460.PeriodVariance.hVar_roughTrunc` (bounded period variance, `PeriodVariance.lean`), and
* `MertensLower`, discharged here from Tau Ceti's Mertens third theorem lower bound
  `TauCeti.exists_pos_prod_primesLE_one_sub_inv_bounds`.

Status: Lean-compiled; the density-one statement is already known (Li, arXiv:2606.17955).
It is **not** pointwise divergence and **not** a solution of Erdős 460.  The diagonal step
from "density zero for each fixed `T`" to a single density-one set along which the sum
tends to infinity (gap B2 of `research/TheoremBConditional.md`) is not formalized here. -/

open Finset Filter
open scoped Topology

namespace Erdos460.PeriodVariance

open Erdos460.DensityOne

/-- The prime factors of `a#` are the primes `≤ a`. -/
theorem primeFactors_primorial (a : ℕ) : (primorial a).primeFactors = Nat.primesLE a := by
  ext p
  simp only [Nat.mem_primeFactors, Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hd, -⟩; exact ⟨(Nat.Prime.dvd_primorial_iff hp).mp hd, hp⟩
  · rintro ⟨hpa, hp⟩; exact ⟨hp, (Nat.Prime.dvd_primorial_iff hp).mpr hpa, primorial_ne_zero a⟩

/-- `MertensLower` holds, by Tau Ceti's lower bound `c / log y ≤ ∏_{p ≤ y} (1 - 1/p)`. -/
theorem mertensLower_holds : MertensLower := by
  obtain ⟨c₁, _c₂, hc₁, -, h⟩ := TauCeti.exists_pos_prod_primesLE_one_sub_inv_bounds
  refine ⟨c₁, hc₁, fun a ha ↦ ?_⟩
  have := (h a (by exact_mod_cast ha)).1
  rw [Nat.floor_natCast] at this
  rw [totient_primorial_div, primeFactors_primorial]
  exact this

/-- **Theorem B (density-one divergence), no hypotheses.** For a greedy set `A n` in either
convention `b` and every real `T`, `#{n < N : weight n (A n) ≤ T} / N → 0`. -/
theorem theoremB (b : Bool) (A : ℕ → Finset ℕ) (hA : ∀ n, Greedy b n (A n)) (T : ℝ) :
    Tendsto (fun N : ℕ ↦ (lowCount (fun n ↦ weight n (A n)) T N : ℝ) / N) atTop (𝓝 0) :=
  theoremB_of_mertens b A hA mertensLower_holds T

end Erdos460.PeriodVariance
