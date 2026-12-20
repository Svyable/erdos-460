module
public import Oscillation

@[expose] public section

/-! Unbounded one-step losses for Erdős 460(iii), even above any fixed
factorization rank. Rank counts prime factors with multiplicity.
We prescribe simultaneous prime-power congruences at the arrival endpoint.
Only the divergence of the odd prime reciprocals is taken from Oscillation. -/

open Finset
namespace Erdos460.RankDrop

noncomputable def band (k n : ℕ) : Finset ℕ :=
  (roughSet n).filter fun m => k ≤ m.primeFactorsList.length

private theorem step (k n : ℕ) (S : Finset ℕ)
    (hs : S ⊆ band k n) (hd : ∀ m ∈ S, m ∉ band k (n+1)) :
    weight n S + weight (n+1) (band k (n+1)) ≤ weight n (band k n) + 1 := by
  classical
  let T := (band k (n+1)).erase n
  have ht : T ⊆ band k n \ S := by
    intro m hm
    obtain ⟨hne, hb⟩ := mem_erase.mp hm
    obtain ⟨hr, hk⟩ := mem_filter.mp hb
    obtain ⟨hi, hrough⟩ := mem_filter.mp hr
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr
      ⟨hl, by omega⟩, ?_⟩, hk⟩, fun h => hd m h hb⟩
    rcases hrough with h | h
    · exact Or.inl h
    · exact Or.inr fun p hp hdv => lt_of_le_of_lt (by omega) (h p hp hdv)
  have ht' : weight (n+1) T ≤ weight n (band k n \ S) := by
    unfold weight
    refine le_trans (b := ∑ m ∈ T, 1 / ((n-m : ℕ) : ℝ)) ?_
      (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro m hm
    have h := (mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_sdiff.mp (ht hm)).1).1).1).2
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0 < n-m by omega)
    · exact_mod_cast (show n-m ≤ n+1-m by omega)
  have hn : weight (n+1) (band k (n+1)) ≤ 1 + weight (n+1) T := by
    have hu : band k (n+1) ⊆ insert n T := by
      intro m hm
      by_cases he : m = n
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨he, hm⟩))
    unfold weight
    refine le_trans (b := ∑ m ∈ insert n T, 1 / ((n+1-m : ℕ) : ℝ))
      (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)) ?_
    rw [sum_insert (show n ∉ T by simp [T])]
    simp
  have he : weight n (band k n \ S) + weight n S = weight n (band k n) :=
    sum_sdiff hs
  linarith

private theorem simultaneous (y k B : ℕ) :
    ∃ N > B, ∀ p : ℕ, p.Prime → p ≤ y → p^(k+1) ∣ N-p ∧ p ∣ N := by
  let P := (Icc 2 y).filter Nat.Prime
  let f := fun p : ℕ => p^(k+1)
  have hpos : ∀ p ∈ P, 0 < f p :=
    fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset (fun p : ℕ => p) f P
    (fun p hp => (hpos p hp).ne') (by
      intro p hp q hq hne
      exact ((Nat.coprime_primes (mem_filter.mp hp).2
        (mem_filter.mp hq).2).mpr hne).pow _ _)
  let D := ∏ p ∈ P, f p
  have hD : 0 < D := prod_pos hpos
  let N := x + D * (B+y+1)
  have hN : B+y < N := by
    have := Nat.mul_le_mul_right (B+y+1) (show 1 ≤ D from hD)
    unfold N
    omega
  refine ⟨N, by omega, ?_⟩
  intro p hp hpy
  have hm : p ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hpy⟩, hp⟩
  have hd : f p ∣ D := dvd_prod_of_mem f hm
  have hz : D * (B+y+1) ≡ 0 [MOD f p] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd _)
  have he : N ≡ p [MOD f p] := by
    simpa only [N, add_zero] using (hx p hm).add hz
  have hdiv := (Nat.modEq_iff_dvd' (show p ≤ N by omega)).mp he.symm
  refine ⟨hdiv, ?_⟩
  have hh : p ∣ N-p := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) hdiv
  simpa only [Nat.sub_add_cancel (show p ≤ N by omega)] using dvd_add hh (dvd_refl p)

/-- At arbitrarily late endpoints, all rank tails through k lose more
than C simultaneously. In particular j = 0 gives the full rough mass. -/
theorem simultaneous_drop (C : ℝ) (k B : ℕ) :
    ∃ n ≥ B, ∀ j ≤ k,
      C + weight (n+1) (band j (n+1)) < weight n (band j n) := by
  classical
  obtain ⟨y, hy⟩ := oddPrimeSum_unbounded (C+1)
  obtain ⟨N, hN, hdiv⟩ := simultaneous y k (B+y+2)
  let P := (Icc 3 y).filter Nat.Prime
  let S := P.image fun p => N-p
  have bounds : ∀ p ∈ P, 3 ≤ p ∧ p ≤ y :=
    fun _ hp => mem_Icc.mp (mem_filter.mp hp).1
  have hmass : C+1 < weight (N-1) S := by
    unfold weight S
    rw [sum_image (by
      intro p hp q hq he
      have hbp := bounds p hp
      have hbq := bounds q hq
      change N-p = N-q at he
      omega)]
    refine lt_of_lt_of_le hy (sum_le_sum ?_)
    intro p hp
    have hb := bounds p hp
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0 < N-1-(N-p) by omega)
    · exact_mod_cast (show N-1-(N-p) ≤ p by omega)
  refine ⟨N-1, by omega, ?_⟩
  intro j hj
  have hs : S ⊆ band j (N-1) := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    have hb := bounds p hp
    have hpr := (mem_filter.mp hp).2
    obtain ⟨hpow, hpn⟩ := hdiv p hpr hb.2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (by omega), Or.inr ?_⟩, ?_⟩
    · intro q hq hqm
      by_contra hnot
      have hbad := le_of_not_gt hnot
      have hqn := (hdiv q hq (by omega)).2
      have hqp := Nat.dvd_sub hqn hqm
      rw [show N-(N-p) = p by omega] at hqp
      have := (hpr.dvd_iff_eq hq.ne_one).mp hqp
      omega
    · have hr := (Nat.primeFactorsList_sublist_of_dvd hpow (by omega)).length_le
      rw [hpr.primeFactorsList_pow, List.length_replicate] at hr
      omega
  have hd : ∀ m ∈ S, m ∉ band j N := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    have hb := bounds p hp
    have hpr := (mem_filter.mp hp).2
    intro h
    have hr := (mem_filter.mp (mem_filter.mp h).1).2
    rcases hr with he | hr
    · omega
    · have := hr p hpr (Nat.dvd_sub (hdiv p hpr hb.2).2 (dvd_refl p))
      omega
  have he : N-1+1 = N := by omega
  have ht := step j (N-1) S hs (by rw [he]; exact hd)
  rw [he] at ht ⊢
  linarith

theorem rough_drop (C : ℝ) (B : ℕ) :
    ∃ n ≥ B, C + weight (n+1) (roughSet (n+1)) < weight n (roughSet n) := by
  obtain ⟨n, hn, h⟩ := simultaneous_drop C 0 B
  exact ⟨n, hn, by simpa [band] using h 0 le_rfl⟩

end Erdos460.RankDrop

#print axioms Erdos460.RankDrop.simultaneous_drop
#print axioms Erdos460.RankDrop.rough_drop
