import research.SupplyBlocks
import ErdosAverageCertificates.Analytic.RoughAsymptotic

open Finset
namespace Erdos460.SupplyBlocks
open ErdosAverageCertificates ProblemSpec PrefixNeighbors

/-- Translate a block of positive marks to the exact endpoint convention. -/
private theorem hit_count {M X d : ℕ} (dm : d ≤ M) :
    (directLongSiftedInterval ((M:ℤ)+1-d) X (primesUpTo d) zeroForbiddenResidues).card ≤
      (hits M X d).card := by
  classical
  apply card_le_card_of_injOn (fun z : ℤ => z.toNat + d)
  · intro z hz
    obtain ⟨lo,hi,ok⟩ := mem_directLongSiftedInterval.mp hz
    have ze : (z.toNat:ℤ) = z := by omega
    change z.toNat + d ∈ hits M X d
    refine mem_filter.mpr ⟨mem_Ioc.mpr (by omega),?_⟩
    rw [Nat.add_sub_cancel]
    change IsRough z.toNat d
    apply isRough_iff_avoidsZeroForbidden.mpr
    rwa [ze]
  · intro i a j b eq
    have := (mem_directLongSiftedInterval.mp a).1
    have := (mem_directLongSiftedInterval.mp b).1
    change i.toNat + d = j.toNat + d at eq
    omega

theorem translated_estimate : Estimate := by
  let c := Real.exp (-Real.eulerMascheroniConstant)
  have cp : 0 < c := Real.exp_pos _
  obtain ⟨U,Y,h⟩ := translatedRoughAsymptotic (c/2) (by positivity)
  refine ⟨c-c/2,U,Y,by linarith,?_⟩
  intro M X d yd dm dx
  exact (h ((M:ℤ)+1-d) X d yd dx).1.trans (Nat.cast_le.mpr (hit_count dm))

/-- Arbitrarily long runs supplied by a common set of distinct old marks,
in every translated block of a sufficiently large polynomial length. -/
theorem common_supply (C : ℝ) :
    ∃ K H₀ : ℕ, ∀ H ≥ H₀, ∀ M : ℕ, ∃ n : ℕ, M+H < n ∧ n ≤ M+H^K ∧ Run C M H n :=
  runs_of_estimate translated_estimate C

theorem simultaneous_runs (C : ℝ) :
    ∃ K H₀ : ℕ, ∀ H ≥ H₀, ∀ M : ℕ, ∃ n : ℕ, M+H < n ∧ n ≤ M+H^K ∧
      ∀ s ≤ H, C < forcedWeight (n-s) ∧
        ∀ b A, Greedy b (n-s) A → C < weight (n-s) (keep (n-s) A) := by
  obtain ⟨K,L,f⟩ := common_supply C
  refine ⟨K,L,?_⟩
  intro H h M
  obtain ⟨n,a,b,r⟩ := f H h M
  exact ⟨n,a,b,run_bounds r⟩

end Erdos460.SupplyBlocks
#print axioms ErdosAverageCertificates.translatedRoughAsymptotic
#print axioms Erdos460.SupplyBlocks.translated_estimate
#print axioms Erdos460.SupplyBlocks.common_supply
#print axioms Erdos460.SupplyBlocks.simultaneous_runs
