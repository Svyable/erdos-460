import research.ExpiryBarrier
import DensityOneUnconditional

open Erdos460.PeriodVariance

namespace Erdos460.Distinct

theorem small_product : SmallProduct := by
  intro D δ hd
  obtain ⟨_,c,_,_,bounds⟩ := TauCeti.exists_pos_prod_primesLE_one_sub_inv_bounds
  obtain ⟨u,hu⟩ := exists_nat_gt (Real.exp (((D:ℝ)+2)*c/δ))
  let Y := u+D^4+2
  have hy : 2 ≤ Y := by omega
  have h2 : (2:ℝ) ≤ Y := by exact_mod_cast hy
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlarge : ((D:ℝ)+2)*c/δ < Real.log Y :=
    (Real.lt_log_iff_exp_lt (by linarith : (0:ℝ)<Y)).mpr
      (hu.trans_le (by exact_mod_cast (show u ≤ Y by omega)))
  have hb := (bounds Y h2).2
  rw [Nat.floor_natCast] at hb
  have he : V Y = ∏ p ∈ (Y : ℕ).primesLE, (1 - (p:ℝ)⁻¹) := by
    rw [V_eq_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero
    field_simp
  refine ⟨Y,by omega,?_⟩
  rw [he]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ D+2)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hlog,mul_comm δ]
  exact ((div_lt_iff₀ hd).mp hlarge).le

/-- Every sufficiently long interval, uniformly in its starting point. -/
theorem packet_banach (L : ℕ) (C : ℝ) :
    BanachZero (fun n => ¬Packet n L C) :=
  (thin_packets mertensLower_holds small_product L C).banach

theorem sparse_banach (D r : ℕ) (hd : 0 < D) (C : ℝ) :
    BanachZero (fun i => ¬Packet (r+D*i) (D+1) C) :=
  (packet_banach (D+1) C).progression r D hd

/-- Rough or full low endpoints are covered by the same sparse residues. -/
theorem low_banach (C : ℝ) :
    BanachZero (fun n => ProblemSpec.forcedWeight n ≤ C ∨
      ∃ b A, Greedy b n A ∧ weight n A ≤ C) := by
  apply Thin.banach
  intro ε he
  obtain ⟨P,hP,S,hs,h⟩ := thin_packets mertensLower_holds small_product 1 C ε he
  refine ⟨P,hP,S,hs,?_⟩
  intro n hn
  apply h
  intro hw
  obtain ⟨_,hr,hf⟩ := packet_pays hw
  rcases hn with hlow|⟨b,A,hg,hlow⟩
  · exact (not_lt_of_ge hlow) hr
  · exact (not_lt_of_ge hlow) (hf b A hg)

end Erdos460.Distinct

#print axioms Erdos460.Distinct.small_product
#print axioms Erdos460.Distinct.packet_banach
#print axioms Erdos460.Distinct.low_banach

#print axioms Erdos460.Distinct.sparse_banach

namespace Erdos460.Distinct
open Filter

theorem slow_prefix (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) (L : ℕ) (C : ℝ) :
    Thin (fun n => ¬CutPacket n L C (f n)) :=
  thin_cut f hf mertensLower_holds small_product L C

/-- The same set is null in every uniform interval test and cofinal. -/
theorem sparse_separation (D r : ℕ) (hd : 0 < D) (C : ℝ) (hc : 0 ≤ C) :
    let E := fun i => ¬CutPacket (r+D*i) (D+1) C (Nat.log 8 (r+D*i))
    BanachZero E ∧ ∀ K : ℕ, ∃ i ≥ K, E i :=
  ⟨(slow_prefix _ log_grows (D+1) C).banach.progression r D hd, log_misses D r hd C hc⟩

end Erdos460.Distinct

#print axioms Erdos460.Distinct.slow_prefix
#print axioms Erdos460.Distinct.sparse_separation
