import SeedRetirement

/-! Exact rough-interval transport for actual owner incidences.
The interval sieve and real-logarithmic specialization are separate
written inputs; no asymptotic assertion is assumed or proved here. -/
namespace Erdos460.RoughOwnerTransport
open Erdos460.Acquisition Erdos460.SeedRetirement

def Rough (m Z : Nat) : Prop :=
  ∀ p, Prime p → p ∣ m → Z < p

theorem rough_of_dvd {m c Z : Nat} (hc : Rough c Z) (hm : m ∣ c) :
    Rough m Z := by
  intro p hp hpm
  exact hc p hp (Nat.dvd_trans hpm hm)

theorem rough_prime_mul {p c Z : Nat} (hp : Prime p) (hZ : Z < p)
    (hc : Rough c Z) : Rough (p*c) Z := by
  intro r hr hrd
  by_cases he : r = p
  · subst r
    exact hZ
  · exact hc r hr ((prime_coprime_distinct hr hp he).dvd_of_dvd_mul_left hrd)

/-- Strict chronology gives a positive index, not a self-row. -/
theorem quotient_coordinates {n b d q : Nat} (hq : 0 < q)
    (hbd : b < d) (hdn : d < n)
    (howner : q ∣ n-b) (hrow : q ∣ n-d) :
    q ∣ d-b ∧ 0 < (d-b)/q ∧ (d-b)/q < (n-b)/q ∧
      (n-b)/q - (d-b)/q = (n-d)/q := by
  have hgap : q ∣ d-b := by
    have hsub := Nat.dvd_sub howner hrow
    rwa [show n-b-(n-d)=d-b by omega] at hsub
  have hM := Nat.div_mul_cancel howner
  have hT := Nat.div_mul_cancel hgap
  have hC := Nat.div_mul_cancel hrow
  have hpos : 0 < (d-b)/q := by
    by_cases hz : (d-b)/q = 0
    · rw [hz, Nat.zero_mul] at hT
      omega
    · exact Nat.pos_of_ne_zero hz
  have hlt : (d-b)/q < (n-b)/q := by
    by_cases he : (d-b)/q < (n-b)/q
    · exact he
    · have hh := Nat.mul_le_mul_right q (show (n-b)/q ≤ (d-b)/q by omega)
      rw [hM,hT] at hh
      omega
  have heq : (n-b)/q = (d-b)/q + (n-d)/q := by
    apply Nat.mul_right_cancel hq
    rw [Nat.add_mul,hM,hT,hC]
    omega
  exact ⟨hgap,hpos,hlt,by omega⟩

/-- Cofactor roughness transports through the actual acquired label.
The target prime must exceed Z. -/
theorem actual_row_transport {n p j q Z : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (hq : Prime q)
    (hZ : Z < p) (hj : j < n/p)
    (hdn : hit n p j < n) (hbefore : tau q < hit n p j)
    (hqc : q ∣ cofactor n p j) (hr : Rough (cofactor n p j) Z) :
    let b := tau q
    let m := (n-b)/q
    let t := (hit n p j-b)/q
    q ∣ hit n p j-b ∧ 0 < t ∧ t < m ∧
      m-t = p*(cofactor n p j/q) ∧ Rough (m-t) Z := by
  dsimp only
  have ho := h.incidence q hq (by omega : tau q < n)
  have hd : q ∣ n-hit n p j := by
    rw [hit_factor hj]
    exact Nat.dvd_mul_left_of_dvd hqc p
  obtain ⟨hgap,ht,htm,he⟩ := quotient_coordinates
    (by have := hq.1; omega) hbefore hdn ho hd
  have hc := Nat.div_mul_cancel hqc
  have hdq := Nat.div_mul_cancel hd
  have hf : (n-hit n p j)/q = p*(cofactor n p j/q) := by
    apply Nat.mul_right_cancel (by have := hq.1; omega : 0 < q)
    rw [hdq,Nat.mul_assoc,hc,hit_factor hj]
  have hdiv : (n-hit n p j)/q ∣ n-hit n p j := ⟨q,hdq.symm⟩
  have hrough : Rough (n-hit n p j) Z := by
    rw [hit_factor hj]
    exact rough_prime_mul hp hZ hr
  refine ⟨hgap,ht,htm,he.trans hf,?_⟩
  rw [he]
  exact rough_of_dvd hrough hdiv

/-- Positive quotient indices in a backward rough interval. -/
noncomputable def roughIndices (m U Z : Nat) : List Nat :=
  open Classical in
  (List.range (U+1)).filter fun t => decide (0 < t ∧ t < m ∧ Rough (m-t) Z)

theorem mem_roughIndices {t m U Z : Nat} :
    t ∈ roughIndices m U Z ↔ 0 < t ∧ t ≤ U ∧ t < m ∧ Rough (m-t) Z := by
  classical
  simp only [roughIndices,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨hU,h0,hm,hr⟩
    exact ⟨h0,by omega,hm,hr⟩
  · rintro ⟨h0,hU,hm,hr⟩
    exact ⟨by omega,h0,hm,hr⟩

/-- Distinct offsets inject into rough indices. Target labels need not. -/
theorem actual_rough_offset_card {n q H Z : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hq : Prime q) (hb : tau q < n)
    (hH : H < n) (ds : List Nat) (hnd : ds.Nodup)
    (hds : ∀ d ∈ ds, tau q < d ∧ d ≤ H ∧ q ∣ n-d ∧ Rough (n-d) Z) :
    ds.length ≤ (roughIndices ((n-tau q)/q) ((H-tau q)/q) Z).length := by
  let f := fun d : Nat => (d-tau q)/q
  have ho := h.incidence q hq hb
  have hf : ∀ d ∈ ds, q ∣ d-tau q ∧ 0 < f d ∧ f d < (n-tau q)/q ∧
      (n-tau q)/q-f d = (n-d)/q := by
    intro d hd
    have hh := hds d hd
    exact quotient_coordinates (by have := hq.1; omega) hh.1 (by omega) ho hh.2.2.1
  have hn : (ds.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hnd)
    intro a b ha hmem hne he
    have ha' := Nat.div_mul_cancel (hf a ha).1
    have hb' := Nat.div_mul_cancel (hf b hmem).1
    dsimp [f] at he
    rw [he,hb'] at ha'
    have haa := (hds a ha).1
    have hbb := (hds b hmem).1
    exact hne (by omega)
  have hsub : ds.map f ⊆ roughIndices ((n-tau q)/q) ((H-tau q)/q) Z := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hgap,hpos,hlt,he⟩ := hf d hd
    have hh := hds d hd
    apply mem_roughIndices.mpr
    refine ⟨hpos,?_,hlt,?_⟩
    · exact Nat.div_le_div_right (by omega : d-tau q ≤ H-tau q)
    · rw [he]
      exact rough_of_dvd hh.2.2.2 ⟨q,(Nat.div_mul_cancel hh.2.2.1).symm⟩
  simpa only [List.length_map] using hn.length_le_of_subset hsub

theorem roughIndices_mono {m U V Z : Nat} (hUV : U ≤ V) :
    (roughIndices m U Z).length ≤ (roughIndices m V Z).length := by
  classical
  have hn : (roughIndices m U Z).Nodup := by
    exact (List.nodup_range (n:=U+1)).filter _
  apply hn.length_le_of_subset
  intro t ht
  obtain ⟨ht0,htU,htm,htr⟩ := mem_roughIndices.mp ht
  exact mem_roughIndices.mpr ⟨ht0,by omega,htm,htr⟩

/-- Multiplicity or common-denominator mass per offset preserves all
target labels. The cap C applies to their combined mass at that offset. -/
theorem actual_weighted_rough_capacity {n q H Z C : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hq : Prime q) (hb : tau q < n)
    (hH : H < n) (ds : List Nat) (hnd : ds.Nodup) (w : Nat → Nat)
    (hds : ∀ d ∈ ds, tau q < d ∧ d ≤ H ∧ q ∣ n-d ∧ Rough (n-d) Z)
    (hw : ∀ d ∈ ds, w d ≤ C) :
    weightedMass w ds ≤ (roughIndices ((n-tau q)/q) (H/q) Z).length*C := by
  have hs := actual_rough_offset_card h hq hb hH ds hnd hds
  have hm := roughIndices_mono (m:=(n-tau q)/q) (Z:=Z)
    (Nat.div_le_div_right (Nat.sub_le H (tau q)) (c:=q))
  exact Nat.le_trans (weighted_card_cap w C ds hw)
    (Nat.mul_le_mul_right C (Nat.le_trans hs hm))

/-- The full interval stays positive at the eventual high-block height.
The actual chronological suffix need not have length at least JR. -/
theorem full_interval_positive {n b H q : Nat}
    (howner : q ∣ n-b) (hb : b ≤ H) (hheight : 2*H < n) :
    H/q < (n-b)/q := by
  have hM := Nat.div_mul_cancel howner
  by_cases hh : H/q < (n-b)/q
  · exact hh
  · have he := Nat.mul_le_mul_right q (show (n-b)/q ≤ H/q by omega)
    have hf := Nat.div_mul_le_self H q
    rw [hM] at he
    omega

/-- The legal small-label condition makes the full sieve interval long. -/
theorem block_interval_long {q p P R J : Nat} (hq : 0 < q)
    (hsmall : R*q < p) (hp : p ≤ 2*P) :
    J*R ≤ (2*J*P)/q := by
  apply (Nat.le_div_iff_mul_le hq).mpr
  calc
    (J*R)*q = J*(R*q) := by simp only [Nat.mul_assoc]
    _ ≤ J*(2*P) := Nat.mul_le_mul_left J (by omega)
    _ = 2*J*P := by simp only [Nat.mul_assoc,Nat.mul_left_comm]

/-- Two genuine arithmetic rows share one quotient index. Their actual
acquisition and roughness properties are replayed by the gcd checker. -/
theorem shared_row_control :
    hit 721 11 0 = 6 ∧ hit 721 13 0 = 6 ∧
    cofactor 721 11 0 = 65 ∧ cofactor 721 13 0 = 55 ∧
    (721-1)/5 = 144 ∧ (6-1)/5 = 1 ∧ 16/5 = 3 := by decide

theorem strict_self_boundary : (6-6)/5 = 0 := by decide

#print axioms rough_of_dvd
#print axioms rough_prime_mul
#print axioms quotient_coordinates
#print axioms actual_row_transport
#print axioms mem_roughIndices
#print axioms actual_rough_offset_card
#print axioms roughIndices_mono
#print axioms actual_weighted_rough_capacity
#print axioms full_interval_positive
#print axioms block_interval_long
#print axioms shared_row_control
#print axioms strict_self_boundary

/-- The rational cap bounds the combined weight at each offset. No
common denominator or loss of target-label multiplicity is needed. -/
theorem rat_weighted_card_cap (w : Nat → Rat) (C : Rat) :
    ∀ ds : List Nat, (∀ d ∈ ds, w d ≤ C) →
      (ds.map w).sum ≤ (ds.length : Rat)*C
  | [], _ => by simp
  | d::ds, h => by
    have hd := h d (by simp)
    have hs := rat_weighted_card_cap w C ds (fun x hx => h x (by simp [hx]))
    calc
      ((d::ds).map w).sum = w d + (ds.map w).sum := rfl
      _ ≤ C + (ds.map w).sum := Rat.add_le_add_right.mpr hd
      _ ≤ C + (ds.length : Rat)*C := Rat.add_le_add_left.mpr hs
      _ = ((d::ds).length : Rat)*C := by
        simp only [List.length_cons, Rat.natCast_add,
          Rat.natCast_ofNat, Rat.add_mul, Rat.one_mul, Rat.add_comm]

/-- Actual distinct rejected offsets, with exact rational weight, fit
inside the chronological rough suffix of this same owner's quotient. -/
theorem actual_rat_weighted_rough_suffix_capacity
    {n q H Z : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hq : Prime q) (hb : tau q < n)
    (hH : H < n) (ds : List Nat) (hnd : ds.Nodup)
    (w : Nat → Rat) (C : Rat) (hC : 0 ≤ C)
    (hds : ∀ d ∈ ds, tau q < d ∧ d ≤ H ∧ q ∣ n-d ∧ Rough (n-d) Z)
    (hw : ∀ d ∈ ds, w d ≤ C) :
    (ds.map w).sum ≤
      ((roughIndices ((n-tau q)/q) ((H-tau q)/q) Z).length : Rat)*C := by
  have hs := actual_rough_offset_card h hq hb hH ds hnd hds
  exact Rat.le_trans (rat_weighted_card_cap w C ds hw)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hs) hC)

/-- Full-interval rational capacity at the actual owner. The row cap C
includes every target-label weight on the row, including shared rows. -/
theorem actual_rat_weighted_rough_capacity
    {n q H Z : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hq : Prime q) (hb : tau q < n)
    (hH : H < n) (ds : List Nat) (hnd : ds.Nodup)
    (w : Nat → Rat) (C : Rat) (hC : 0 ≤ C)
    (hds : ∀ d ∈ ds, tau q < d ∧ d ≤ H ∧ q ∣ n-d ∧ Rough (n-d) Z)
    (hw : ∀ d ∈ ds, w d ≤ C) :
    (ds.map w).sum ≤
      ((roughIndices ((n-tau q)/q) (H/q) Z).length : Rat)*C := by
  have hm := roughIndices_mono (m:=(n-tau q)/q) (Z:=Z)
    (Nat.div_le_div_right (Nat.sub_le H (tau q)) (c:=q))
  exact Rat.le_trans
    (actual_rat_weighted_rough_suffix_capacity h hq hb hH ds hnd w C hC hds hw)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hm) hC)

#print axioms rat_weighted_card_cap
#print axioms actual_rat_weighted_rough_suffix_capacity
#print axioms actual_rat_weighted_rough_capacity
end Erdos460.RoughOwnerTransport
