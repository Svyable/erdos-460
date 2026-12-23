/-
Copyright 2026 Sven Hardy Benson.
Released under the MIT license as described in the file LICENSE.
-/
import research.MovingLateSupply
import research.WheelDensity
open Finset
namespace Erdos460.MovingLate
noncomputable section
open Classical
set_option maxHeartbeats 3000000

def Nscale (k : ℕ) : ℕ := 16^(2*k+3)
def bigPrimes (k : ℕ) := (Ico (k+2) (2*k+2)).biUnion primeBand
def bBand (j : ℕ) := Ico (2^j) (2^(j+1))
def bOffsets (k : ℕ) := (Ico k (4*k)).biUnion bBand

lemma bigPrimes_mem {k p : ℕ} (hp : p∈bigPrimes k) :
    Nat.Prime p ∧ 2*Nscale k<p*p ∧ p≤Nscale k := by
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  obtain ⟨hp,hprime⟩ := mem_filter.mp hp
  have h1 := (mem_Ioc.mp hp).1
  have h2 := (mem_Ioc.mp hp).2
  have hj1 := (mem_Ico.mp hj).1
  have hj2 := (mem_Ico.mp hj).2
  have h3 : 16^(k+2)≤16^j := Nat.pow_le_pow_right (by norm_num) hj1
  have h4 : 16^(j+1)≤Nscale k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 16^(k+2)*16^(k+2)=16*Nscale k := by
    unfold Nscale
    rw [← pow_add,← pow_succ']
    congr 1; omega
  have h6 := Nat.mul_le_mul (show 16^(k+2)≤p by omega) (show 16^(k+2)≤p by omega)
  have hn : 0<Nscale k := by unfold Nscale; positivity
  exact ⟨hprime,by omega,h2.trans h4⟩

lemma primeBand_disj : Set.PairwiseDisjoint (Set.univ : Set ℕ) primeBand := by
  intro i _ j _ hij
  change Disjoint (primeBand i) (primeBand j)
  rw [disjoint_left]
  intro p hi hj
  have ha := mem_Ioc.mp (mem_filter.mp hi).1
  have hb := mem_Ioc.mp (mem_filter.mp hj).1
  rcases lt_or_gt_of_ne hij with h|h
  · have hh : 16^(i+1)≤16^j := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have hh : 16^(j+1)≤16^i := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

lemma bigPrimes_supply : ∃ K : ℕ, ∀ k≥K,
    (1:ℝ)/64≤∑ p∈bigPrimes k,1/(p:ℝ) := by
  obtain ⟨J,hJ⟩ := prime_band_mass
  refine ⟨max 1 J,?_⟩
  intro k hk
  have hdis : (↑(Ico (k+2) (2*k+2)) : Set ℕ).PairwiseDisjoint primeBand :=
    fun i _ j _ hij => primeBand_disj (Set.mem_univ i) (Set.mem_univ j) hij
  unfold bigPrimes
  rw [sum_biUnion hdis]
  calc
    _ ≤ ∑ _j∈Ico (k+2) (2*k+2), (1:ℝ)/(16*(2*(k:ℝ)+2)) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
      simp only [show 2*k+2-(k+2)=k by omega]
      have hk' : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
      rw [mul_one_div]
      apply (le_div_iff₀ (by positivity : 0<16*(2*(k:ℝ)+2))).mpr
      linarith
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      have hj' : (j:ℝ)+1≤2*(k:ℝ)+2 := by exact_mod_cast (show j+1≤2*k+2 by have := (mem_Ico.mp hj).2; omega)
      exact (one_div_le_one_div_of_le (by positivity) (by linarith : 16*((j:ℝ)+1)≤16*(2*(k:ℝ)+2))).trans
        (hJ j (by have := (mem_Ico.mp hj).1; omega))

lemma floor_half {N p : ℕ} (hp : 0<p) (hN : p≤N) :
    (N:ℝ)/(2*(p:ℝ))≤(N/p:ℕ) := by
  have hd := Nat.mod_add_div N p
  have hm := Nat.mod_lt N hp
  have hq : 1≤N/p := Nat.div_pos hN hp
  apply (div_le_iff₀ (by positivity : 0<2*(p:ℝ))).mpr
  exact_mod_cast (show N≤(N/p)*(2*p) by
    have hh := Nat.mul_le_mul_left p hq
    rw [mul_comm p] at hd
    nlinarith)

lemma bigPrimes_slots : ∃ K : ℕ, ∀ k≥K,
    (Nscale k:ℝ)/128 ≤ ((∑ p∈bigPrimes k,Nscale k/p : ℕ):ℝ) := by
  obtain ⟨K,hK⟩ := bigPrimes_supply
  refine ⟨K,?_⟩
  intro k hk
  have h := hK k hk
  have hN : 0≤(Nscale k:ℝ) := by positivity
  calc
    _ ≤ ((Nscale k:ℝ)/2)*(∑ p∈bigPrimes k,1/(p:ℝ)) := by nlinarith
    _ ≤ _ := by
      rw [mul_sum,Nat.cast_sum]
      apply sum_le_sum
      intro p hp
      convert floor_half (bigPrimes_mem hp).1.pos (bigPrimes_mem hp).2.2 using 1
      ring

lemma bOffsets_mem {k b : ℕ} (hb : b∈bOffsets k) :
    0<b ∧ (2*b+1)*(2*b+1)≤Nscale k ∧ 2^k≤b := by
  obtain ⟨j,hj,hb⟩ := mem_biUnion.mp hb
  have h := mem_Ico.mp hb
  have hj1 := (mem_Ico.mp hj).1
  have hj2 := (mem_Ico.mp hj).2
  have h1 : 2^k≤2^j := Nat.pow_le_pow_right (by norm_num) hj1
  have h2 : 2^(j+1)≤2^(4*k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2*b+1≤2*2^(4*k) := by omega
  have h4 := Nat.mul_le_mul h3 h3
  have h5 : (2*2^(4*k))*(2*2^(4*k))≤Nscale k := by
    unfold Nscale
    rw [show (16:ℕ)=2^4 by norm_num,←pow_mul,←pow_succ',←pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact ⟨lt_of_lt_of_le (by positivity : 0<2^k) (h1.trans h.1),h4.trans h5,h1.trans h.1⟩

lemma bBand_disj : Set.PairwiseDisjoint (Set.univ : Set ℕ) bBand := by
  intro i _ j _ hij
  change Disjoint (bBand i) (bBand j)
  rw [disjoint_left]
  intro b hi hj
  have ha := mem_Ico.mp hi
  have hb := mem_Ico.mp hj
  rcases lt_or_gt_of_ne hij with h|h
  · have hh : 2^(i+1)≤2^j := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have hh : 2^(j+1)≤2^i := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

lemma bBand_mass (j : ℕ) : (1:ℝ)/4≤∑ b∈bBand j,1/(2*(b:ℝ)+1) := by
  have hpos : 0<(2:ℝ)^j := by positivity
  calc
    _ = ∑ _b∈bBand j,1/(4*(2:ℝ)^j) := by
      rw [sum_const,nsmul_eq_mul,bBand,Nat.card_Ico,pow_succ']
      rw [show 2*2^j-2^j=2^j by omega]
      push_cast
      field_simp
    _ ≤ _ := by
      apply sum_le_sum
      intro b hb
      have h := (mem_Ico.mp hb).2
      rw [pow_succ'] at h
      have h' : (2*b+1:ℕ)≤4*2^j := by omega
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast h'

lemma bOffsets_mass (k : ℕ) : 3*(k:ℝ)/4≤∑ b∈bOffsets k,1/(2*(b:ℝ)+1) := by
  have hdis : (↑(Ico k (4*k)) : Set ℕ).PairwiseDisjoint bBand :=
    fun i _ j _ hij => bBand_disj (Set.mem_univ i) (Set.mem_univ j) hij
  unfold bOffsets
  rw [sum_biUnion hdis]
  calc
    _ = ∑ _j∈Ico k (4*k),(1:ℝ)/4 := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 4*k-k=3*k by omega]
      push_cast; ring
    _ ≤ _ := sum_le_sum fun j _=> bBand_mass j

/-- There are genuine rejected offsets, all with a late prime label, whose
raw reciprocal mass exceeds any constant multiple of the genuine selected
mass, with the lower offset bound also tending to infinity. -/
theorem moving_late_mass_unbounded_ratio (C : ℝ) (hC : 0<C) (A : ℕ) :
    ∃ n k : ℕ, A≤k ∧ n=2*(n/2)+1 ∧ 2*Nscale k<n ∧
      C*recipMass (positiveSelected n) <
        ∑ b∈bOffsets k, if ∃ p∈bigPrimes k,
          2*b+1<p ∧ p∣n-(2*b+1) ∧ ¬Erdos460.Acquisition.selected n (2*b+1)
        then 1/(2*(b:ℝ)+1) else 0 := by
  obtain ⟨K,hK⟩ := bigPrimes_slots
  obtain ⟨D,hD⟩ := full_mass_uniform_log (1/(32768*C)) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_ge (1024*C*max 0 D+100+A+K)
  have hk1 : 1≤k := by
    have hh : 0≤1024*C*max 0 D := by positivity
    have hk' : (1:ℝ)≤k := by linarith
    exact_mod_cast hk'
  have hkA : A≤k := by
    have hh : 0≤1024*C*max 0 D := by positivity
    exact_mod_cast (show (A:ℝ)≤k by linarith)
  have hkK : K≤k := by
    have hh : 0≤1024*C*max 0 D := by positivity
    exact_mod_cast (show (K:ℝ)≤k by linarith)
  let N := Nscale k
  let B := bOffsets k
  let P := bigPrimes k
  let mass := fun m : ℕ => ∑ b∈B, if ∃ p∈P,
    2*b+1<p ∧ p∣(2*m+1)-(2*b+1) ∧ ¬Erdos460.Acquisition.selected (2*m+1) (2*b+1)
    then 1/(2*(b:ℝ)+1) else 0
  have hN : 0<N := by unfold N Nscale; positivity
  have hav := actual_late_mass_average N P B
    (fun p hp=>⟨(bigPrimes_mem hp).1,(bigPrimes_mem hp).2.1⟩)
    (fun b hb=>⟨(bOffsets_mem hb).1,(bOffsets_mem hb).2.1⟩)
  have hprod : (N:ℝ)*((k:ℝ)/512)≤∑ m∈Ioc N (2*N),mass m := by
    refine le_trans ?_ hav
    have hs := hK k hkK
    have hb := bOffsets_mass k
    have hn : 0≤(N:ℝ)/128 := by positivity
    have hr : 0≤3*(k:ℝ)/4 := by positivity
    have hh := mul_le_mul hs hb hr (by positivity : 0≤((∑ p∈P,N/p : ℕ):ℝ))
    nlinarith
  have hsome : ∃ m∈Ioc N (2*N), (k:ℝ)/512≤mass m := by
    by_contra! contra
    have hlt := sum_lt_sum_of_nonempty (s:=Ioc N (2*N))
      (show (Ioc N (2*N)).Nonempty from ⟨N+1, mem_Ioc.mpr ⟨by omega,by omega⟩⟩) contra
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*N-N=N by omega] at hlt
    linarith
  obtain ⟨m,hm,hmass⟩ := hsome
  let n := 2*m+1
  have hn : 0<n := by unfold n; omega
  have hnle : n≤2^(8*k+15) := by
    have hm' := (mem_Ioc.mp hm).2
    have he : 8*N=2^(8*k+15) := by
      unfold N Nscale
      rw [show (16:ℕ)=2^4 by norm_num,←pow_mul,show (8:ℕ)=2^3 by norm_num,←pow_add]
      congr 1; omega
    unfold n
    omega
  have hlog := Real.log_le_log (by exact_mod_cast hn : (0:ℝ)<n) (by exact_mod_cast hnle : (n:ℝ)≤(2:ℝ)^(8*k+15))
  rw [Real.log_pow] at hlog
  have hl2 : Real.log 2≤1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh ⊢
    exact hh
  have hnlog : 1+Real.log n≤8*(k:ℝ)+16 := by
    push_cast at hlog
    have hm : 0≤8*(k:ℝ)+15 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hl2 hm
    linarith
  have hfull := hD n
  have hε : 0<1/(32768*C) := by positivity
  have hfull' := hfull.trans (add_le_add (le_refl D) (mul_le_mul_of_nonneg_left hnlog hε.le))
  have hscaled := mul_le_mul_of_nonneg_left hfull' hC.le
  have hCD : 1024*C*D≤(k:ℝ)-100 := by
    have hmax := mul_le_mul_of_nonneg_left (le_max_right 0 D) (show 0≤1024*C by positivity)
    linarith
  have he : C*(D+1/(32768*C)*(8*(k:ℝ)+16))=C*D+(8*(k:ℝ)+16)/32768 := by
    field_simp
  rw [he] at hscaled
  refine ⟨n,k,hkA,by unfold n; omega,by unfold n; have := (mem_Ioc.mp hm).1; omega,?_⟩
  change C*recipMass (positiveSelected n)<mass m
  linarith

#print axioms moving_late_mass_unbounded_ratio

end
end Erdos460.MovingLate
