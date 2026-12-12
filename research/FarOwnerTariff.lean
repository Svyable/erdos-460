import SeedRetirement

namespace Erdos460.FarOwnerTariff
open Erdos460.Acquisition
open Erdos460.SeedRetirement

/-- Positive-owner counterpart of the seed progression bound, with the
actual chronological deadline b rather than the unshifted origin. -/
theorem positive_owner_row_card {n q b H : Nat} {tau : Nat → Nat} {ds : List Nat}
    (h : Ledger n tau) (hq : Prime q) (hb : tau q = b)
    (hH : H < n) (hn : ds.Nodup)
    (hh : ∀ d ∈ ds, b < d ∧ d ≤ H ∧ q ∣ n-d) :
    ds.length ≤ (H-b)/q := by
  by_cases hBH : b ≤ H
  · have hbn : b < n := by omega
    have hqb : q ∣ n-b := by
      rw [← hb]
      exact h.incidence q hq (by omega)
    let es := ds.map (fun d => d-b)
    have hes : es.Nodup := by
      dsimp only [es]
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hn)
      intro a c ha hc hne he
      have ha' := hh a ha
      have hc' := hh c hc
      exact hne (by omega)
    have hslots : ∀ e ∈ es, 0 < e ∧ e ≤ H-b ∧ q ∣ (n-b)-e := by
      intro e he
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
      obtain ⟨hbd,hdH,hdiv⟩ := hh d hd
      exact ⟨by omega,by omega,by
        rw [show (n-b)-(d-b)=n-d by omega]
        exact hdiv⟩
    have hcap := seed_hit_card (by have := hq.1; omega : 0 < q)
      hqb (by omega : H-b < n-b) hes hslots
    simpa only [es,List.length_map] using hcap
  · have hempty : ds = [] := by
      cases ds with
      | nil => rfl
      | cons d rest =>
        have hh' := hh d (by simp)
        omega
    simp [hempty]

/-- Row multiplicity is billed by mass, not by a false label injection. -/
theorem positive_owner_weighted_cap {n q b H C : Nat}
    {tau : Nat → Nat} {ds : List Nat}
    (w : Nat → Nat) (h : Ledger n tau) (hq : Prime q)
    (hb : tau q = b) (hH : H < n) (hn : ds.Nodup)
    (hh : ∀ d ∈ ds, b < d ∧ d ≤ H ∧ q ∣ n-d)
    (hc : ∀ d ∈ ds, w d ≤ C) :
    weightedMass w ds ≤ ((H-b)/q)*C :=
  Nat.le_trans (weighted_card_cap w C ds hc)
    (Nat.mul_le_mul_right C (positive_owner_row_card h hq hb hH hn hh))

/-- Exact common-denominator reciprocal comparison: q >= F*b makes
the prime's charge at most 1/F of the owner's reciprocal cost. -/
theorem far_reciprocal_scaled {F b q u v T : Nat}
    (hb : 0 < b) (hf : F*b ≤ q)
    (hu : q*u = T) (hv : b*v = T) :
    F*u ≤ v := by
  by_cases h : F*u ≤ v
  · exact h
  · have hle := Nat.mul_le_mul_right u hf
    have hlt := Nat.mul_lt_mul_of_pos_left (by omega : v < F*u) hb
    rw [hu] at hle
    rw [hv,show b*(F*u)=F*b*u by simp [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]] at hlt
    omega

/-- Sum a per-owner charge bound over the actual owner support. The
arithmetic estimate giving the per-owner cap is deliberately external. -/
theorem sum_scaled_tariffs (F K : Nat) (charge cost : Nat → Nat) :
    ∀ bs : List Nat, (∀ b ∈ bs, F*charge b ≤ K*cost b) →
      F*weightedMass charge bs ≤ K*weightedMass cost bs
  | [], _ => by simp [weightedMass]
  | b::bs,h => by
    have hb := h b (by simp)
    have hs := sum_scaled_tariffs F K charge cost bs (fun d hd => h d (by simp [hd]))
    simp only [weightedMass,Nat.mul_add]
    omega

#print axioms positive_owner_row_card
#print axioms positive_owner_weighted_cap
#print axioms far_reciprocal_scaled
#print axioms sum_scaled_tariffs
end Erdos460.FarOwnerTariff
