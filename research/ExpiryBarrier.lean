import research.Banach

namespace Erdos460.Distinct
open DeepBlocks ProblemSpec

/-- One block contains every class modulo D. At every point of that block
the rough interval beyond D is empty through a prescribed cutoff AND through
a logarithmic cutoff in the actual endpoint. -/
theorem empty_block (D K Y : ℕ) (hd : 0 < D) :
    ∃ N ≥ K, D ∣ N ∧ ∀ h < D, ∀ a : ℕ, D < a →
      (a ≤ Y ∨ 8^a ≤ N+h) → ¬ Rough (N+h-a) a := by
  let Q := D * (K+D+Y+1)
  let Z := Q+D
  let N := Q * primorial Z
  have hq : K+D+Y+1 ≤ Q := Nat.le_mul_of_pos_left _ hd
  have hn : Q ≤ N := Nat.le_mul_of_pos_right Q (primorial_pos Z)
  refine ⟨N,by omega,dvd_mul_of_dvd_left (Nat.dvd_mul_right D (K+D+Y+1)) _,?_⟩
  intro h hh a ha hx
  have hsize : N+h < 8^Z := by
    calc
      N+h ≤ Q*4^Z + D*4^Z := Nat.add_le_add (Nat.mul_le_mul_left Q
        (primorial_le_four_pow Z)) (hh.le.trans (Nat.le_mul_of_pos_right _ (by positivity)))
      _ = Z*4^Z := by rw [← Nat.add_mul]
      _ < 2^Z*4^Z := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
      _ = 8^Z := by rw [← mul_pow, show (2:ℕ)*4 = 8 by decide]
  have hz : a ≤ Z := by
    rcases hx with hy|hy
    · omega
    · by_contra! he
      exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 8) he.le))
        (hy.trans_lt hsize)
  let d := a-h
  have h1 : 1 < d := by unfold d; omega
  have hp := Nat.minFac_prime (show d ≠ 1 by omega)
  have hl := Nat.minFac_le (show 0 < d by omega)
  have hdN : d.minFac ∣ N := dvd_mul_of_dvd_right
    ((Nat.Prime.dvd_primorial_iff hp).mpr (by have : d ≤ a := Nat.sub_le _ _; omega)) _
  have hf := Nat.dvd_sub hdN (Nat.minFac_dvd d)
  rw [show N-d=N+h-a by unfold d; omega] at hf
  rintro (he|hr)
  · rw [he] at hf
    exact hp.not_dvd_one hf
  · have := hr _ hp hf
    have : d ≤ a := Nat.sub_le _ _
    omega

/-- Any proposed successful certificate in the sparse class must sometimes
use offsets beyond both bounds, even for a single fixed positive target. -/
theorem beyond_prefix (D r K Y : ℕ) (hd : 0 < D) :
    ∃ t ≥ K, D ∣ t-r ∧ ∀ m ∈ roughSet t, D < t-m →
      Y < t-m ∧ t < 8^(t-m) := by
  classical
  obtain ⟨N,hN,hdN,h⟩ := empty_block D (K+r) Y hd
  let u := r%D
  have hu : u < D := Nat.mod_lt _ hd
  have hur : u ≤ r := Nat.mod_le _ _
  refine ⟨N+u,by omega,?_,?_⟩
  · rw [show N+u-r=N-(r-u) by omega]
    exact Nat.dvd_sub hdN (Nat.dvd_sub_mod _)
  · intro m hm hmD
    have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
    have hr : Rough m (N+u-m) := (Finset.mem_filter.mp hm).2
    have hf : ¬ (N+u-m ≤ Y ∨ 8^(N+u-m) ≤ N+u) := by
      intro hx
      apply h u hu _ hmD hx
      rwa [show N+u-(N+u-m)=m by omega]
    exact ⟨lt_of_not_ge (fun hy => hf (.inl hy)),lt_of_not_ge (fun hy => hf (.inr hy))⟩

end Erdos460.Distinct

#print axioms Erdos460.Distinct.empty_block
#print axioms Erdos460.Distinct.beyond_prefix

namespace Erdos460.Distinct
open Filter

theorem log_grows : Tendsto (Nat.log 8) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (8^b)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

theorem log_misses (D r : ℕ) (hd : 0 < D) (C : ℝ) (hc : 0 ≤ C) :
    ∀ K : ℕ, ∃ i ≥ K, ¬CutPacket (r+D*i) (D+1) C (Nat.log 8 (r+D*i)) := by
  classical
  intro K
  obtain ⟨t,ht,⟨i,hi⟩,h⟩ := beyond_prefix D r (r+D*K+1) 0 hd
  have he : r+D*i=t := by omega
  have hk : K ≤ i := by
    by_contra! hlt
    have := Nat.mul_lt_mul_of_pos_left hlt hd
    omega
  refine ⟨i,hk,?_⟩
  rw [he]
  rintro ⟨S,hs,_,hm,hcut⟩
  have hS : S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha1,haD,han,h4,_⟩ := member (hs ha)
    have hle : a ≤ a^4 := by simpa using Nat.pow_le_pow_right ha1 (show 1 ≤ 4 by decide)
    have hr : t-a ∈ roughSet t := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,Or.inr ?_⟩
      intro p hp hp'
      have := Nat.minFac_le_of_dvd hp.two_le hp'
      omega
    have hu := (h _ hr (by omega)).2
    rw [show t-(t-a)=a by omega] at hu
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 8) (hcut a ha)).trans
      (Nat.pow_log_le_self 8 (by omega)))) hu
  rw [hS,Finset.sum_empty] at hm
  exact (not_lt_of_ge hc) hm

end Erdos460.Distinct

#print axioms Erdos460.Distinct.log_grows
#print axioms Erdos460.Distinct.log_misses
