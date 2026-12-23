import research.Pincer
open Finset
namespace Erdos460.HeightSieve

/-- Actual translated marks shared by every endpoint in the window. -/
def Pays (C : ℝ) (c r : ℕ) (S : Finset ℕ) : Prop :=
  ∀ t : ℕ, c-r ≤ t → t ≤ c+r →
    S ⊆ roughSet t ∧ (∀ m ∈ S, Nat.log 8 t < t-m) ∧ C < weight t S

/-- Give the midpoint even the marks it cannot select, including all
reflections from the right. Only the support and distance enter. -/
theorem corridor {q n h B : ℕ} (hs : (4*q+2)^2 ≤ B) (hb : B ≤ h)
    (hn : h ≤ n) {S : Finset ℕ}
    (ht : ∀ m ∈ S, m ≤ n-h+B.sqrt ∧ n-h ≤ m+B.sqrt) :
    q * weight n S ≤ (1:ℝ) := by
  let u := B.sqrt
  have hu : 4*q+2 ≤ u := Nat.le_sqrt'.mpr hs
  have hsq : u*u ≤ B := Nat.sqrt_le _
  have hd : u < h := by nlinarith
  have hsize : S.card ≤ 2*u+1 := by
    have sub : S ⊆ Icc (n-h-u) (n-h+u) := by
      intro m hm
      have hm' : m ≤ n-h+u ∧ n-h ≤ m+u := ht m hm
      exact mem_Icc.mpr ⟨by omega,hm'.1⟩
    have hc := card_le_card sub
    rw [Nat.card_Icc] at hc
    omega
  have he : q*S.card ≤ h-u := by
    apply (Nat.mul_le_mul_left q hsize).trans
    have hl : q*(2*u+1)+u ≤ h := by nlinarith [Nat.mul_le_mul_right u hu]
    omega
  have hp : (0:ℝ) < ((h-u:ℕ):ℝ) := by exact_mod_cast (show 0 < h-u by omega)
  unfold weight
  calc
    _ ≤ (q:ℝ) * ∑ _m ∈ S, (1:ℝ)/((h-u:ℕ):ℝ) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun m hm => ?_) (by positivity)
      have hm' : m ≤ n-h+u ∧ n-h ≤ m+u := ht m hm
      exact one_div_le_one_div_of_le hp (by exact_mod_cast (show h-u ≤ n-m by omega))
    _ ≤ 1 := by
      rw [sum_const,nsmul_eq_mul,mul_one_div,← mul_div_assoc,div_le_one hp]
      exact_mod_cast he

theorem pair_cost {C : ℝ} {n B L q h : ℕ} (hr : (4*q+2)^2 ≤ B)
    (hf : 4*B ≤ n) (hl : B ≤ h) (hh : h ≤ 3*B)
    (hS : LocalWindow C (n-h) L B.sqrt) (hT : LocalWindow C (n+h) L B.sqrt) :
    ∃ S T, Pays C (n-h) L S ∧ Pays C (n+h) L T ∧
      (∀ m ∈ T, n < m ∧ m < 2*n) ∧
      (q:ℝ) * weight n (S ∪ T.image (fun m => 2*n-m)) ≤ 1 := by
  obtain ⟨_,S,hs,hw⟩ := hS
  obtain ⟨_,T,ht,hw'⟩ := hT
  have hu : 4*q+2 ≤ B.sqrt := Nat.le_sqrt'.mpr hr
  have hsq := Nat.sqrt_le B
  have hd : B.sqrt < B := by nlinarith
  have hright (m : ℕ) (hm' : m ∈ T) : n < m ∧ m < 2*n := by
    have he : m < n+h ∧ n+h-m ≤ B.sqrt := ht m hm'
    omega
  refine ⟨S,T,hw,hw',hright,corridor hr hl (by omega) ?_⟩
  intro m hmem
  rcases mem_union.mp hmem with h1|h2
  · have he : m < n-h ∧ n-h-m ≤ B.sqrt := hs m h1
    omega
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h2
    have he : a < n+h ∧ n+h-a ≤ B.sqrt := ht a ha
    omega

theorem tiny_pair (hm : DensityOne.MertensLower) (C : ℝ) (q : ℕ) :
    ∃ M K : ℕ, ∀ n ≥ K, let B := radiusBound M n; let L := Nat.log 2 n;
      ∃ h S T, B ≤ h ∧ h ≤ 3*B ∧ 4*B ≤ n ∧
        Pays C (n-h) L S ∧ Pays C (n+h) L T ∧
        (∀ m ∈ T, n < m ∧ m < 2*n) ∧
        (q:ℝ) * weight n (S ∪ T.image (fun m => 2*n-m)) ≤ 1 := by
  obtain ⟨M,K,hK⟩ := narrow_middle hm C
  let R := (4*q+2)^2
  refine ⟨M,K+2^(2^R),?_⟩
  intro n hn B L
  obtain ⟨hf,h,hl,hh,hs,ht⟩ := hK n ((Nat.le_add_right _ _).trans hn)
  have hR : 2^R ≤ L := Nat.le_log_of_pow_le (by decide)
    ((Nat.le_add_left _ K).trans hn)
  have hv : R ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) hR
  have step (x : ℕ) : x ≤ exponent M x := by
    have := Nat.le_mul_of_pos_left (x+6) (by positivity : 0 < (2:ℕ)^M)
    unfold exponent; nlinarith
  have hr : R ≤ B := hv.trans ((step _).trans ((step _).trans Nat.lt_two_pow_self.le))
  obtain ⟨S,T,h1,h2,h3,h4⟩ := pair_cost hr hf hl hh hs ht
  exact ⟨h,S,T,hl,hh,hf,h1,h2,h3,h4⟩

end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.corridor
#print axioms Erdos460.HeightSieve.tiny_pair

namespace Erdos460.HeightSieve
/-- Count overlaps with multiplicity across distinct scales. -/
theorem multiscale (hm : DensityOne.MertensLower) (C : ℝ) (q J : ℕ) (hJ : 0 < J) :
    ∃ M K : ℕ, ∀ n ≥ K, let B := radiusBound M n; let L := Nat.log 2 n;
      ∃ (h : Fin J → ℕ) (S T : Fin J → Finset ℕ),
        (∀ j : Fin J, 4^j.val*B ≤ h j ∧ h j ≤ 3*(4^j.val*B) ∧
          Pays C (n-h j) L (S j) ∧ Pays C (n+h j) L (T j) ∧
          ∀ m ∈ T j, n < m ∧ m < 2*n) ∧
        (q:ℝ) * (∑ j : Fin J, weight n (S j ∪ (T j).image (fun m => 2*n-m))) ≤ 1 := by
  obtain ⟨M,K,hK⟩ := all_bands hm C
  obtain ⟨Y,hY⟩ := many_fit M J
  let R := (4*(J*q)+2)^2
  refine ⟨M,K+Y+2^(2^R),?_⟩
  intro n hn B L
  have hR : 2^R ≤ L := Nat.le_log_of_pow_le (by decide)
    ((Nat.le_add_left _ (K+Y)).trans hn)
  have hv : R ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) hR
  have step (x : ℕ) : x ≤ exponent M x := by
    have := Nat.le_mul_of_pos_left (x+6) (by positivity : 0 < (2:ℕ)^M)
    unfold exponent; nlinarith
  have hr : R ≤ B := hv.trans ((step _).trans ((step _).trans Nat.lt_two_pow_self.le))
  have fit : 4*(4^J*B) ≤ n := hY n ((Nat.le_add_left Y K).trans ((Nat.le_add_right _ _).trans hn))
  have one (j : Fin J) : ∃ (h : ℕ) (S T : Finset ℕ),
      (4^j.val*B ≤ h ∧ h ≤ 3*(4^j.val*B) ∧ Pays C (n-h) L S ∧ Pays C (n+h) L T ∧
        ∀ m ∈ T, n < m ∧ m < 2*n) ∧
      ((J*q:ℕ):ℝ) * weight n (S ∪ T.image (fun m => 2*n-m)) ≤ 1 := by
    have hlo : B ≤ 4^j.val*B := Nat.le_mul_of_pos_left _ (by positivity)
    have hf : 4*(4^j.val*B) ≤ n := (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right B
      (Nat.pow_le_pow_right (by decide) j.isLt.le))).trans fit
    obtain ⟨h,hl,hu,hs,ht⟩ := (hK n ((Nat.le_add_right K Y).trans ((Nat.le_add_right _ _).trans hn))).2 _ hlo hf
    obtain ⟨S,T,h1,h2,h3,h4⟩ := pair_cost (hr.trans hlo) hf hl hu hs ht
    exact ⟨h,S,T,⟨hl,hu,h1,h2,h3⟩,h4⟩
  choose h S T hh using one
  refine ⟨h,S,T,fun j => (hh j).1,?_⟩
  have le := sum_le_sum (s:=univ) (fun j _ => (hh j).2)
  rw [← mul_sum,Nat.cast_mul,mul_assoc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  exact le_of_mul_le_mul_left le (by exact_mod_cast hJ : (0:ℝ) < J)

end Erdos460.HeightSieve
#print axioms Erdos460.HeightSieve.multiscale
