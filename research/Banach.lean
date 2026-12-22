import research.Distinct

/-! Uniform intervals for the strict fourth-power packets of Distinct.lean.
The exceptional set in the finite collision lemma need not itself be periodic.
We transport the successful witnesses instead. -/

open Finset Filter Erdos460.DensityOne Erdos460.PeriodVariance
namespace Erdos460.Distinct
open Fourth DeepBlocks ProblemSpec

/- Uniformity in the starting point is part of the conclusion. -/
open Classical in
def BanachZero (E : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ x : ℕ,
    (((Ico x (x+H)).filter E).card : ℝ) < ε * H

/-- Arbitrarily thin periodic supersets, with no exceptional initial segment. -/
def Thin (E : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, 0 < P ∧ ∃ S : Finset ℕ,
    (S.card : ℝ) ≤ ε * P ∧ ∀ n, E n → n % P ∈ S

theorem Thin.banach {E : ℕ → Prop} (ht : Thin E) : BanachZero E := by
  classical
  intro ε he
  obtain ⟨P,hP,S,hS,hs⟩ := ht (ε/4) (by positivity)
  refine ⟨P,?_⟩
  intro H hH x
  let U := (Ico x (x+H)).filter E
  let f := fun n : ℕ => (n%P,(n-x)/P)
  have hcard : U.card ≤ S.card * (H/P+1) := by
    rw [← card_range (H/P+1),← card_product]
    refine card_le_card_of_injOn f ?_ ?_
    · intro n hn
      obtain ⟨hi,hne⟩ := mem_filter.mp hn
      have := mem_Ico.mp hi
      exact mem_product.mpr ⟨hs n hne,mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : n-x ≤ H)))⟩
    · intro n hn m hm heq
      have h1 := mem_Ico.mp (mem_filter.mp hn).1
      have h2 := mem_Ico.mp (mem_filter.mp hm).1
      have hq : (n-x)/P=(m-x)/P := congrArg Prod.snd heq
      have hr : n ≡ m [MOD P] := congrArg Prod.fst heq
      have hr' : (n-x)%P = (m-x)%P := by
        apply Nat.ModEq.add_left_cancel' x
        rwa [Nat.add_sub_of_le h1.1,Nat.add_sub_of_le h2.1]
      have h := Nat.mod_add_div (n-x) P
      rw [hr',hq,Nat.mod_add_div] at h
      omega
  have hsize : P * (H/P+1) ≤ 2*H := by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mul_div_le H P
    omega
  have hh : (0:ℝ) < H := by exact_mod_cast hP.trans_le hH
  calc
    (U.card:ℝ) ≤ S.card * ((H/P+1:ℕ):ℝ) := by exact_mod_cast hcard
    _ ≤ ε/4 * P * ((H/P+1:ℕ):ℝ) := mul_le_mul_of_nonneg_right hS (by positivity)
    _ = ε/4 * ((P * (H/P+1) : ℕ):ℝ) := by rw [Nat.cast_mul,mul_assoc]
    _ ≤ ε/4 * (2*H) := mul_le_mul_of_nonneg_left (by exact_mod_cast hsize) (by positivity)
    _ < ε*H := by nlinarith

/-- Relative upper Banach density zero along each fixed progression. -/
theorem BanachZero.progression {E : ℕ → Prop} (h : BanachZero E)
    (r d : ℕ) (hd : 0 < d) : BanachZero (fun i => E (r+d*i)) := by
  classical
  intro ε he
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨K,hK⟩ := h (ε/d) (by positivity)
  refine ⟨K,?_⟩
  intro H hH x
  have hb := hK (d*H) (hH.trans (Nat.le_mul_of_pos_left H hd)) (r+d*x)
  rw [Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ hd'.ne'] at hb
  refine lt_of_le_of_lt ?_ hb
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun i => r+d*i) ?_ ?_
  · intro i hi
    obtain ⟨hmem,he'⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp hmem
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.add_le_add_left (Nat.mul_le_mul_left d h1) r,?_⟩,he'⟩
    rw [Nat.add_assoc,← Nat.mul_add]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h2 hd) r
  · intro i _ j _ hij
    exact Nat.mul_left_cancel hd (Nat.add_left_cancel hij)

private theorem rough_min {n a : ℕ} (hn : a+2 ≤ n) (s : ℕ) :
    RoughAt s a n ↔ s < (n-a).minFac := by
  have hp := Nat.minFac_prime (show n-a ≠ 1 by omega)
  constructor
  · intro h
    by_contra! hx
    apply h _ (Nat.mem_primesLE.mpr ⟨hx,hp⟩)
    rw [← Int.natCast_sub (by omega : a ≤ n)]
    exact Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)
  · intro h p hpm hd
    obtain ⟨hl,hp'⟩ := Nat.mem_primesLE.mp hpm
    rw [← Int.natCast_sub (by omega : a ≤ n)] at hd
    have := Nat.minFac_le_of_dvd hp'.two_le (Int.natCast_dvd_natCast.mp hd)
    omega

/-- Once a least factor is visible, no larger lift of the residue can change it. -/
theorem frozen {n r a Y : ℕ} (hr : r = n % primorial Y) (ha : a+2 ≤ r)
    (hv : ¬ RoughAt Y a r) : (n-a).minFac = (r-a).minFac := by
  have hle : r ≤ n := by rw [hr]; exact Nat.mod_le _ _
  have h := not_lt.mp (mt (rough_min ha Y).mpr hv)
  have eq : ∀ s ≤ Y, s < (r-a).minFac ↔ s < (n-a).minFac := by
    intro s hs
    rw [← rough_min ha,← rough_min (show a+2 ≤ n by omega)]
    have per : Function.Periodic (RoughAt s a) (primorial Y) := by
      obtain ⟨k,hk⟩ := primorial_dvd_primorial hs
      rw [hk,mul_comm]
      exact (roughAt_periodic s a).nat_mul k
    rw [hr,per.map_mod_nat]
  have := eq (r-a).minFac h
  by_cases hl : (n-a).minFac ≤ Y
  · have := eq (n-a).minFac hl
    omega
  · omega

/-- Restrict the witnesses to an arbitrary prefix. -/
def CutPacket (n L : ℕ) (C : ℝ) (F : ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ pool n L ∧ Set.InjOn (expires n) (S : Set ℕ) ∧
    C < ∑ a ∈ S, (1:ℝ)/a ∧ ∀ a ∈ S, a ≤ F

theorem CutPacket.packet {n L F : ℕ} {C : ℝ} (h : CutPacket n L C F) : Packet n L C := by
  obtain ⟨S,hs,hi,hc,_⟩ := h
  exact ⟨S,hs,hi,hc⟩

/-- Test a bounded prefix at the least representative, then lift the
distinct expiry witnesses, including their exact prime labels. -/
theorem lift_packet {n r Y D B L F : ℕ} (hF : D ≤ F) {C : ℝ}
    (hr : r = n % primorial Y) (hd : D+2 ≤ r) (hb : 2 ≤ B) (hl : L ≤ B)
    (hs : C+B < score D r) (hgood : r ∉ bad (primorial Y) B)
    (hv : ∀ a ∈ Icc 1 D, ¬ RoughAt Y a r) : CutPacket n L C F := by
  let S := (Icc 1 D).filter fun a => B ≤ a ∧ RoughAt (a^4) a r
  have hle : r ≤ n := by rw [hr]; exact Nat.mod_le _ _
  have hrp : r < primorial Y := by rw [hr]; exact Nat.mod_lt _ (primorial_pos Y)
  have sub : S ⊆ pool r B := by
    intro a ha
    obtain ⟨hi,h⟩ := mem_filter.mp ha
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,by omega⟩,h⟩
  have row : ∀ a ∈ S, (n-a).minFac = (r-a).minFac := fun a ha =>
    frozen hr (member (sub ha)).2.2.1 (hv a (mem_filter.mp ha).1)
  refine ⟨S,?_,?_,?_,fun a ha => (mem_Icc.mp (mem_filter.mp ha).1).2.trans hF⟩
  · intro a ha
    obtain ⟨h1,hb',han,h4,_⟩ := member (sub ha)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,by omega⟩,hl.trans hb',
      (rough_min (by omega) _).mpr ?_⟩
    rwa [row a ha]
  · intro a ha b hbb he
    apply separate hrp hb hgood (sub ha) (sub hbb)
    have := (member (sub ha)).2.2.1
    have := (member (sub hbb)).2.2.1
    unfold expires at he ⊢
    rw [row a ha,row b hbb] at he
    omega
  ·
    let U := (Icc 1 D).filter fun a => RoughAt (a^4) a r
    have he : score D r = ∑ a ∈ U, (1:ℝ)/a := by
      unfold U score hit
      rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      split <;> simp
    have he' : U.filter (fun a => B ≤ a) = S := by
      ext a
      simp only [U,S,mem_filter]
      tauto
    have hsplit := sum_filter_add_sum_filter_not U (fun a => B ≤ a) (fun a => (1:ℝ)/a)
    rw [he',← he] at hsplit
    have ht : (∑ a ∈ U with ¬ B ≤ a, (1:ℝ)/a) ≤ B := by
      let R := U.filter fun a => ¬ B ≤ a
      have hR : R ⊆ range B := fun a ha => mem_range.mpr (lt_of_not_ge (mem_filter.mp ha).2)
      calc
        _ ≤ ∑ _a ∈ R, (1:ℝ) := by
          refine sum_le_sum fun a ha => ?_
          have h1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
          exact div_le_self (by norm_num) (by exact_mod_cast h1)
        _ ≤ (B:ℝ) := by
          rw [sum_const,nsmul_eq_mul,mul_one]
          exact_mod_cast (card_le_card hR).trans_eq (card_range B)
    linarith

private theorem small_score (hm : MertensLower) (T δ : ℝ) (hd : 0 < δ) :
    ∃ D : ℕ, ∀ Y ≥ D^4, (lowCount (score D) T (primorial Y) : ℝ) ≤ δ * primorial Y := by
  let M := 2/δ+1
  obtain ⟨D,hD⟩ := ((growing hm).eventually (eventually_ge_atTop (T+M))).exists
  let P := primorial (D^4)
  let μ := periodMean (score D) P
  change T+M ≤ μ at hD
  have hM : 1 ≤ M := by unfold M; linarith [show 0 ≤ 2/δ by positivity]
  have hT : T < μ := by linarith
  have h2 : 2 ≤ δ * (μ-T)^2 := by
    have he : 2/δ ≤ (μ-T)^2 := by
      have h0 : 2/δ+1 ≤ μ-T := by unfold M at hD; linarith
      nlinarith
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp he
  have hv := lowCount_period_mul_le (f:=score D) (primorial_pos (D^4)) hT
  have hP : (lowCount (score D) T P : ℝ) ≤ δ * P := by
    apply le_of_mul_le_mul_right _ (show 0 < (μ-T)^2 by exact sq_pos_of_pos (sub_pos.mpr hT))
    calc
      _ ≤ (P:ℝ) * periodVar (score D) P := hv
      _ ≤ P * 2 := mul_le_mul_of_nonneg_left (variance D) (by positivity)
      _ ≤ P * (δ * (μ-T)^2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  refine ⟨D,?_⟩
  intro Y hY
  obtain ⟨k,hk⟩ := primorial_dvd_primorial hY
  rw [hk,mul_comm,lowCount_mul_period (Fourth.periodic D),Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ (k:ℝ) * (δ * P) := mul_le_mul_of_nonneg_left hP (by positivity)
    _ = _ := by unfold P; ring

private theorem invisible (Y D : ℕ) :
    ((((Icc 1 D).biUnion fun a => (range (primorial Y)).filter
      (RoughAt Y a)).card : ℕ) : ℝ) ≤ D * V Y * primorial Y := by
  let P := primorial Y
  have hP : (0:ℝ) < P := by exact_mod_cast primorial_pos Y
  let f := fun a : ℕ => (range P).filter (RoughAt Y a)
  calc
    _ ≤ ((∑ a ∈ Icc 1 D, (f a).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
    _ = ∑ _a ∈ Icc 1 D, V Y * P := by
      rw [Nat.cast_sum]
      refine sum_congr rfl fun a _ => ?_
      have hh : ((f a).card:ℝ) * P = P * phiP Y := by
        exact_mod_cast card_roughAt_mul (le_refl Y) (a:ℤ)
      unfold V
      change _ = (phiP Y:ℝ)/P * P
      rw [div_mul_cancel₀ _ hP.ne']
      exact mul_right_cancel₀ hP.ne' (hh.trans (mul_comm _ _))
    _ = _ := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,← mul_assoc]

/-- Small sieve product, discharged from the upper Mertens estimate. -/
def SmallProduct : Prop := ∀ D : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ Y ≥ D^4, (D+2:ℝ)*V Y ≤ δ

/-- A *single* periodic cover works at every height, for any fixed tolerance. -/
theorem thin_cut (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) (hm : MertensLower) (hv : SmallProduct) (L : ℕ) (C : ℝ) :
    Thin (fun n => ¬CutPacket n L C (f n)) := by
  classical
  intro ε he
  let δ := ε/4
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨u,hu⟩ := exists_nat_gt (4/δ)
  let B := u+L+2
  have hb : 2 ≤ B := by omega
  have hb' : 4 ≤ δ * (B:ℝ) := by
    have hh := hu.trans_le (by exact_mod_cast (show u ≤ B by omega) : (u:ℝ) ≤ B)
    rw [mul_comm]
    exact ((div_lt_iff₀ hd).mp hh).le
  obtain ⟨D,hD⟩ := small_score hm (C+B) δ hd
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hf.eventually (eventually_ge_atTop D))
  let A := D+K
  have hDA : D ≤ A := by unfold A; omega
  obtain ⟨Y,hy,hY⟩ := hv A δ hd
  let P := primorial Y
  have hp : 0 < P := primorial_pos _
  have hp' : (0:ℝ) < P := by exact_mod_cast hp
  let U := (Icc 1 D).biUnion fun a => (range P).filter (RoughAt Y a)
  let W := (range P).filter fun r => score D r ≤ C+B
  have hW : (W.card:ℝ) ≤ δ*P := hD Y ((Nat.pow_le_pow_left hDA 4).trans hy)
  have hDA' : (D:ℝ) ≤ A := by exact_mod_cast hDA
  have hU : (U.card:ℝ) ≤ δ*P := by
    have hh : (D:ℝ)*V Y ≤ δ :=
      (mul_le_mul_of_nonneg_right (by linarith : (D:ℝ) ≤ A+2) (V_nonneg Y)).trans hY
    exact (invisible Y D).trans (mul_le_mul_of_nonneg_right hh hp'.le)
  have hstart : ((range (A+2)).card:ℝ) ≤ δ*P := by
    rw [card_range,Nat.cast_add,Nat.cast_ofNat]
    have hphi : (1:ℝ) ≤ phiP Y := by exact_mod_cast (phiP_pos Y)
    have hh : V Y * P = (phiP Y:ℝ) := div_mul_cancel₀ _ hp'.ne'
    calc
      (A:ℝ)+2 ≤ (A+2:ℝ)*phiP Y := le_mul_of_one_le_right (by positivity) hphi
      _ = ((A+2:ℝ)*V Y)*P := by rw [mul_assoc,hh]
      _ ≤ _ := mul_le_mul_of_nonneg_right hY hp'.le
  have hbad : ((bad P B).card:ℝ) ≤ δ*P := by
    refine (collision_bound P B (by omega)).trans ?_
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < B by omega))]
    exact (mul_le_mul_of_nonneg_right hb' hp'.le).trans_eq (by ring)
  refine ⟨P,hp,range (A+2) ∪ W ∪ bad P B ∪ U,?_,?_⟩
  · have hc : (range (A+2) ∪ W ∪ bad P B ∪ U).card ≤
        (range (A+2)).card + W.card + (bad P B).card + U.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
    have hh := Nat.cast_le (α:=ℝ) |>.mpr hc
    simp only [Nat.cast_add] at hh
    have hsum : δ*P+δ*P+δ*P+δ*P = ε*P := by unfold δ; ring
    linarith
  · intro n hn
    let r := n%P
    have hr : r < P := Nat.mod_lt _ hp
    change r ∈ _
    simp only [mem_union]
    by_contra! hh
    apply hn
    have hra : A+2 ≤ r := le_of_not_gt (fun h => hh.1.1.1 (mem_range.mpr h))
    have hrn : r ≤ n := Nat.mod_le _ _
    have hka : K ≤ A := by unfold A; omega
    apply lift_packet (Y:=Y) (r:=r) (B:=B) (D:=D) (hK n (by omega)) rfl
    · omega
    · exact hb
    · omega
    · exact lt_of_not_ge fun h => hh.1.1.2 (mem_filter.mpr ⟨mem_range.mpr hr,h⟩)
    · exact hh.1.2
    · intro a ha hx
      exact hh.2 (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_range.mpr hr,hx⟩⟩)

theorem thin_packets (hm : MertensLower) (hv : SmallProduct) (L : ℕ) (C : ℝ) :
    Thin (fun n => ¬Packet n L C) := by
  intro ε he
  obtain ⟨P,hP,S,hS,h⟩ := thin_cut id tendsto_id hm hv L C ε he
  exact ⟨P,hP,S,hS,fun n hn => h n fun hc => hn hc.packet⟩

end Erdos460.Distinct

#print axioms Erdos460.Distinct.thin_cut

#print axioms Erdos460.Distinct.Thin.banach
#print axioms Erdos460.Distinct.frozen
#print axioms Erdos460.Distinct.lift_packet
#print axioms Erdos460.Distinct.thin_packets

#print axioms Erdos460.Distinct.BanachZero.progression
