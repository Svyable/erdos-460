import research.HeightTail
import DensityOneUnconditional

open Erdos460.DeepBlocks Erdos460.PeriodVariance
namespace Erdos460.HeightSieve

/-- At arbitrarily late endpoints the entire logarithmic prefix except 1
is empty, yet the tail alone beats any prescribed target. -/
theorem empty_prefix_large_tail (C : ℝ) (K : ℕ) :
    ∃ n ≥ K, (∀ a : ℕ, 2 ≤ a → a ≤ Nat.log 8 n → ¬ Rough (n-a) a) ∧
      C < past n (Nat.log 8 n) := by
  classical
  obtain ⟨Z,_,n,hn,hp,hl,hc⟩ := trap_tail mertensLower_holds K C
  have hz : Nat.log 8 n ≤ Z := Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hl)
  refine ⟨n,hn,?_,hc.trans_le ?_⟩
  · intro a ha hb
    have hq := Nat.minFac_prime (show a ≠ 1 by omega)
    have hf := Nat.minFac_le (show 0 < a by omega)
    have hd := Nat.dvd_sub (dvd_trans ((Nat.Prime.dvd_primorial_iff hq).mpr
      (by omega : a.minFac ≤ Z)) hp) (Nat.minFac_dvd a)
    rintro (he|hr)
    · rw [he] at hd
      exact hq.not_dvd_one hd
    · exact (not_lt_of_ge hf) (hr _ hq hd)
  · unfold past weight
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro m hm
    obtain ⟨hm',hd⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hm',hz.trans_lt hd⟩

end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.empty_prefix_large_tail
