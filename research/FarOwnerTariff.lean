import SeedRetirement

/-! Exact positive-owner progression capacity and weighted far-edge tariff.
The incidence upper bound and finite label-count cap remain explicit
hypotheses; no analytic input is hidden in a declaration. -/
namespace Erdos460.FarOwnerTariff
open Erdos460.Acquisition
open Erdos460.SeedRetirement

theorem positive_owner_gap {n q b d : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hq : Prime q) (ho : tau q = b)
    (hbd : b < d) (hdn : d < n) (hqd : q ∣ n-d) :
    q ∣ d-b := by
  have hqb : q ∣ n-b := by
    rw [← ho]
    exact h.incidence q hq (by omega)
  have hg := Nat.dvd_sub hqb hqd
  rwa [show n-b-(n-d)=d-b by omega] at hg

/-- Translation from an actual positive owner, with the owner itself
excluded. The available length is H-b, not H. -/
theorem positive_owner_hit_card {n q b H : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hq : Prime q) (ho : tau q = b)
    (hbH : b ≤ H) (hH : H < n) {ds : List Nat} (hn : ds.Nodup)
    (hds : ∀ d ∈ ds, b < d ∧ d ≤ H ∧ q ∣ n-d) :
    ds.length ≤ (H-b)/q := by
  have hqb : q ∣ n-b := by
    rw [← ho]
    exact h.incidence q hq (by omega)
  have hnd : (ds.map (fun d => d-b)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hn)
    intro d e hd he hne heq
    have hd' := (hds d hd).1
    have he' := (hds e he).1
    exact hne (by omega)
  have hhit : ∀ e ∈ ds.map (fun d => d-b),
      0 < e ∧ e ≤ H-b ∧ q ∣ (n-b)-e := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    obtain ⟨hbd,hdH,hqd⟩ := hds d hd
    refine ⟨by omega,by omega,?_⟩
    rwa [show n-b-(d-b)=n-d by omega]
  have hq0 : 0 < q := by have := hq.1; omega
  have hc := seed_hit_card (n:=n-b) (q:=q) (H:=H-b)
    hq0 hqb (by omega) hnd hhit
  simpa only [List.length_map] using hc

theorem weighted_positive_owner_capacity {n q b H C : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hq : Prime q) (ho : tau q = b)
    (hbH : b ≤ H) (hH : H < n) {ds : List Nat} (hn : ds.Nodup)
    (hds : ∀ d ∈ ds, b < d ∧ d ≤ H ∧ q ∣ n-d)
    (w : Nat → Nat) (hc : ∀ d ∈ ds, w d ≤ C) :
    weightedMass w ds ≤ ((H-b)/q)*C :=
  Nat.le_trans (weighted_card_cap w C ds hc)
    (Nat.mul_le_mul_right C (positive_owner_hit_card h hq ho hbH hH hn hds))

/-- The far label is a real positive selected offset, not an artificial
per-prime charge. The same owner can occur in several label incidences. -/
theorem actual_owner_cost_support {n q b : Nat} {tau : Nat → Nat}
    (hq : Prime q) (ho : tau q = b) (hb : 0 < b) (hbn : b < n) :
    b ∈ costSupport n tau := by
  classical
  unfold costSupport
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hbn,?_⟩
  simp only [decide_eq_true_eq]
  exact ⟨hb,Or.inr ⟨q,hq,ho⟩⟩

theorem weighted_mass_scale (T : Nat) (f : Nat → Nat) :
    ∀ xs : List Nat, weightedMass (fun x => T*f x) xs = T*weightedMass f xs
  | [] => by simp [weightedMass]
  | x::xs => by
    simp only [weightedMass,weighted_mass_scale T f xs,Nat.mul_add]

theorem weighted_mass_mono (f g : Nat → Nat) :
    ∀ xs : List Nat, (∀ x ∈ xs, f x ≤ g x) →
      weightedMass f xs ≤ weightedMass g xs
  | [], _ => by simp [weightedMass]
  | x::xs, h => by
    have hx := h x (by simp)
    have hs := weighted_mass_mono f g xs (fun y hy => h y (by simp [hy]))
    simp only [weightedMass]
    omega

/-- All masses are exact nonnegative integer multiples of a common
reciprocal denominator S. The assumed incidence bound is q*m ≤ L*S.
This charges a far label to its actual owner, with no counting shortcut. -/
theorem scaled_far_label {b q T S L w m : Nat}
    (hb : 0 < b) (hfar : T*b ≤ q) (hinc : q*m ≤ L*S)
    (hrec : b*w = S) : T*m ≤ L*w := by
  have h : b*(T*m) ≤ b*(L*w) := by
    calc
      b*(T*m) = (T*b)*m := by ac_rfl
      _ ≤ q*m := Nat.mul_le_mul_right m hfar
      _ ≤ L*S := hinc
      _ = b*(L*w) := by rw [← hrec]; ac_rfl
  exact Nat.le_of_mul_le_mul_left h hb

/-- The owner fiber count K is explicit, not assumed to be one.
Each owner is billed once in the outer sum, while every actual label
incidence is included in the inner sum. Use the deduplicated costSupport
as owners to recover the selected reciprocal sum at the SAME endpoint. -/
theorem scaled_far_owner_tariff
    (owners : List Nat) (pool : Nat → List Nat)
    (mass : Nat → Nat → Nat) (w : Nat → Nat) (T K L S : Nat)
    (howner : ∀ b ∈ owners, 0 < b ∧ b*w b = S)
    (hcap : ∀ b ∈ owners, (pool b).length ≤ K)
    (hfar : ∀ b ∈ owners, ∀ q ∈ pool b, T*b ≤ q)
    (hinc : ∀ b ∈ owners, ∀ q ∈ pool b, q*mass b q ≤ L*S) :
    T*weightedMass (fun b => weightedMass (mass b) (pool b)) owners
      ≤ (K*L)*weightedMass w owners := by
  have hfiber : ∀ b ∈ owners,
      T*weightedMass (mass b) (pool b) ≤ (K*L)*w b := by
    intro b hb
    have h := weighted_card_cap (fun q => T*mass b q) (L*w b)
      (pool b) (fun q hq =>
        scaled_far_label (howner b hb).1 (hfar b hb q hq)
          (hinc b hb q hq) (howner b hb).2)
    rw [weighted_mass_scale] at h
    calc
      T*weightedMass (mass b) (pool b) ≤ (pool b).length*(L*w b) := h
      _ ≤ K*(L*w b) := Nat.mul_le_mul_right _ (hcap b hb)
      _ = (K*L)*w b := by ac_rfl
  have h := weighted_mass_mono
    (fun b => T*weightedMass (mass b) (pool b))
    (fun b => (K*L)*w b) owners hfiber
  simpa only [weighted_mass_scale] using h

/-- Exact residual arithmetic: removal of all far-edge incidences
cannot lose more demand than their total mass. -/
theorem residual_after_far {D removed residual cap : Nat}
    (hpart : D = removed+residual) (hcap : removed ≤ cap) :
    D-cap ≤ residual := by omega

#print axioms positive_owner_gap
#print axioms positive_owner_hit_card
#print axioms weighted_positive_owner_capacity
#print axioms actual_owner_cost_support
#print axioms weighted_mass_scale
#print axioms weighted_mass_mono
#print axioms scaled_far_label
#print axioms scaled_far_owner_tariff
#print axioms residual_after_far

end Erdos460.FarOwnerTariff
