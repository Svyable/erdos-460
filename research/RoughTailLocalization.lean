module
public import research.RoughTailLocalizationCore
public import ErdosAverageCertificates.Certificates.PowerTail

@[expose] public section
open Filter

namespace Erdos460.RoughTailLocalization
open ErdosAverageCertificates

/-- The already proved upper sieve bounds the rough contribution at offsets
at least `n^θ`, uniformly in the endpoint. -/
theorem eventually_longWeight_le (θ : ℝ) (hθ : 0 < θ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, longWeight θ n ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := exists_crudeIntervalSieve_absoluteConstant
  refine ⟨4*C / (θ * Real.log 2), eventually_atTop.mpr ⟨2 ^ fixedPowerLogThreshold θ, ?_⟩⟩
  intro n hn
  have hnpos : 0 < n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  exact (longWeight_le_offsetTail θ n _ (dyadicPowerCutoff_cast_le_rpow hθ hnpos)).trans
    (show offsetTail n (dyadicPowerCutoff θ n) ≤ _ from
      roughPowerResidual_dyadicPower_le hCpos.le hC hθ hn)

/-- For any fixed positive power, only the offsets strictly below that
power matter for pointwise rough divergence. This is a localization, not
a proof that the remaining short sum diverges. -/
theorem tendsto_forcedWeight_iff_shortWeight (θ : ℝ) (hθ : 0 < θ) :
    Tendsto ProblemSpec.forcedWeight atTop atTop ↔
      Tendsto (shortWeight θ) atTop atTop := by
  obtain ⟨C, hC⟩ := eventually_longWeight_le θ hθ
  exact tendsto_iff_of_longWeight_bounded θ C hC

end Erdos460.RoughTailLocalization

#print axioms Erdos460.RoughTailLocalization.eventually_longWeight_le
#print axioms Erdos460.RoughTailLocalization.tendsto_forcedWeight_iff_shortWeight
