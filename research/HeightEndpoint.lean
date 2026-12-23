import research.Midpoint
import DensityOneUnconditional

open Erdos460.DeepBlocks Erdos460.PeriodVariance
namespace Erdos460.HeightSieve

/-- At arbitrarily late endpoints the entire logarithmic prefix except 1
is empty, yet the tail alone beats any prescribed target. -/
theorem empty_prefix_large_tail (C : ℝ) (K : ℕ) :
    ∃ n ≥ K, (∀ a : ℕ, 2 ≤ a → a ≤ Nat.log 8 n → ¬ Rough (n-a) a) ∧
      C < past n (Nat.log 8 n) := by
  classical
  obtain ⟨Z,_,n,hn,hp,hl,hc⟩ := trap_tail mertensLower_holds (K+1) C
  have hz : Nat.log 8 n ≤ Z := Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hl)
  refine ⟨n,by omega,?_,hc.trans_le ?_⟩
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

namespace Erdos460.HeightSieve

theorem frequent_tail (C : ℝ) :
    ∃ M K : ℕ, ∀ X ≥ K, reach M X ≤ X ∧
      ∃ i < reach M X, C < past (X+i) (Nat.log 8 (X+i)) :=
  near_all mertensLower_holds C

/-- Every low endpoint forces a large contribution born entirely in the
subsequent short interval, outside the new logarithmic prefix. -/
theorem fresh_after_low (C T : ℝ) :
    ∃ M K : ℕ, ∀ X ≥ K, ProblemSpec.forcedWeight X ≤ C →
      ∃ i < reach M X, T < weight (X+i) ((roughSet (X+i)).filter
        fun m => Nat.log 8 (X+i) < X+i-m ∧ X ≤ m) := by
  classical
  obtain ⟨M,K,h⟩ := frequent_tail (C+T)
  refine ⟨M,K,?_⟩
  intro X hx hc
  obtain ⟨i,hi,ht⟩ := (h X hx).2
  refine ⟨i,hi,?_⟩
  let S := (roughSet (X+i)).filter fun m => Nat.log 8 (X+i) < X+i-m
  have hold : weight (X+i) (S.filter (fun m => ¬X ≤ m)) ≤ C := by
    refine le_trans ?_ ((past_le (n:=X) (t:=X+i) (D:=i) (by omega) le_rfl).trans hc)
    unfold past weight
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro m hm
    obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,by omega⟩
  have he : weight (X+i) (S.filter (fun m => X ≤ m)) +
      weight (X+i) (S.filter (fun m => ¬X ≤ m)) = past (X+i) (Nat.log 8 (X+i)) :=
    Finset.sum_filter_add_sum_filter_not (s:=S) (p:=fun m => X ≤ m)
      (f:=fun m => (1:ℝ)/((X+i-m:ℕ):ℝ))
  have hw : T < weight (X+i) (S.filter (fun m => X ≤ m)) := by linarith
  simpa only [S,Finset.filter_filter] using hw

end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.frequent_tail
#print axioms Erdos460.HeightSieve.fresh_after_low

namespace Erdos460.HeightSieve

theorem mirror_closure (C : ℝ) (R K : ℕ) :
    closure (address '' {c | K ≤ c ∧ ∃ r ≥ R, Window C c r}) = closure (Set.range address) :=
  dense_windows mertensLower_holds C R K

theorem mirror_shadow (f : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, (∀ j, j ≤ g j ∧ Window j (g j) j) ∧
      ∀ k, ∀ᶠ j in Filter.atTop, address (g j) k = address (f j) k :=
  shadows mertensLower_holds f

end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.mirror_closure
#print axioms Erdos460.HeightSieve.mirror_shadow

namespace Erdos460.HeightSieve
theorem mirror_intervals (C : ℝ) :
    ∃ M K : ℕ, ∀ X ≥ K, let L := Nat.log 8 X;
      ∃ t < X + L + reach M (X+L), X+L ≤ t ∧
        ∀ r D : ℕ, 0 < D → 2*r+D ≤ L → ∀ x : ℕ,
          ∃ c, c % D = x % D ∧ X ≤ c-r ∧ c+r ≤ t ∧ Window C c r :=
  local_windows mertensLower_holds C
end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.mirror_intervals

namespace Erdos460.HeightSieve
theorem symmetric_pincer (C : ℝ) :
    ∃ M K : ℕ, ∀ n ≥ K, let B := radiusBound M n; let L := Nat.log 2 n;
      4*B ≤ n ∧ ∃ h, B ≤ h ∧ h ≤ 3*B ∧ Window C (n-h) L ∧ Window C (n+h) L :=
  fixed_middle mertensLower_holds C
end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.symmetric_pincer

namespace Erdos460.HeightSieve
theorem midpoint_barrier (C : ℝ) (q : ℕ) :
    ∃ M K : ℕ, ∀ n ≥ K, let B := radiusBound M n; let L := Nat.log 2 n;
      ∃ h S T, B ≤ h ∧ h ≤ 3*B ∧ 4*B ≤ n ∧
        Pays C (n-h) L S ∧ Pays C (n+h) L T ∧
        (∀ m ∈ T, n < m ∧ m < 2*n) ∧
        (q:ℝ) * weight n (S ∪ T.image (fun m => 2*n-m)) ≤ 1 :=
  tiny_pair mertensLower_holds C q
end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.midpoint_barrier

namespace Erdos460.HeightSieve
theorem many_midpoint_barriers (C : ℝ) (q J : ℕ) (hJ : 0 < J) :
    ∃ M K : ℕ, ∀ n ≥ K, let B := radiusBound M n; let L := Nat.log 2 n;
      ∃ (h : Fin J → ℕ) (S T : Fin J → Finset ℕ),
        (∀ j : Fin J, 4^j.val*B ≤ h j ∧ h j ≤ 3*(4^j.val*B) ∧
          Pays C (n-h j) L (S j) ∧ Pays C (n+h j) L (T j) ∧
          ∀ m ∈ T j, n < m ∧ m < 2*n) ∧
        (q:ℝ) * (∑ j : Fin J, weight n (S j ∪ (T j).image (fun m => 2*n-m))) ≤ 1 :=
  multiscale mertensLower_holds C q J hJ
end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.many_midpoint_barriers
