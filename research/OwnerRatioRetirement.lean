import SeedRetirement

namespace Erdos460.OwnerRatioRetirement
open Erdos460.Acquisition Erdos460.SeedRetirement

/-- Shift the actual positive owner to zero: no artificial first row
is charged, and the bound is the remaining window, not its full length. -/
theorem positive_owner_progression_card {n q H : Nat} {tau : Nat → Nat}
    (ledger : Ledger n tau) (hq : Prime q) (hpos : 0 < tau q)
    (hb : tau q ≤ H) (hH : H < n) {ds : List Nat} (hn : ds.Nodup)
    (h : ∀ d ∈ ds, tau q < d ∧ d ≤ H ∧ q ∣ n-d) :
    ds.length ≤ (H-tau q)/q := by
  let f := fun d : Nat => d-tau q
  have hnd : (ds.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hn)
    intro a b ha hb' hne he
    have ha' := h a ha
    have hb'' := h b hb'
    dsimp [f] at he
    omega
  have hq0 : 0 < q := by have := hq.1; omega
  have hqn := ledger.incidence q hq (by omega : tau q < n)
  have hshift : ∀ e ∈ ds.map f,
      0 < e ∧ e ≤ H-tau q ∧ q ∣ (n-tau q)-e := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    obtain ⟨hd₁,hd₂,hd₃⟩ := h d hd
    dsimp [f]
    refine ⟨by omega,by omega,?_⟩
    rw [show n-tau q-(d-tau q)=n-d by omega]
    exact hd₃
  have hc := seed_hit_card hq0 hqn (by omega : H-tau q < n-tau q) hnd hshift
  simpa only [List.length_map] using hc

theorem mul_weightedMass (K : Nat) (w : Nat → Nat) (xs : List Nat) :
    weightedMass (fun q => K*w q) xs = K*weightedMass w xs := by
  induction xs with
  | nil => simp [weightedMass]
  | cons x xs ih => simp only [weightedMass,ih,Nat.mul_add]

/-- Each large-label incidence obeys q*m(q) ≤ C. If K*b ≤ q,
then K*b pays the entire weighted label bill, up to the label count.
The same label may occur in many distinct target rows. -/
theorem owner_ratio_budget (b K C L : Nat) (qs : List Nat) (m : Nat → Nat)
    (hlen : qs.length ≤ L)
    (h : ∀ q ∈ qs, K*b ≤ q ∧ q*m q ≤ C) :
    K*b*weightedMass m qs ≤ L*C := by
  have hcap := weighted_card_cap (fun q => K*b*m q) C qs (by
    intro q hq
    obtain ⟨hr,hc⟩ := h q hq
    exact Nat.le_trans (Nat.mul_le_mul_right (m q) hr) hc)
  rw [mul_weightedMass] at hcap
  exact Nat.le_trans hcap (Nat.mul_le_mul_right C hlen)

/-- Exact common-denominator reciprocal owner cost, without approximating
the row mass by the number of rows. -/
theorem scaled_reciprocal_tariff (b K C L T cost : Nat)
    (qs : List Nat) (m : Nat → Nat) (hb : 0 < b)
    (hcost : b*cost=T) (hlen : qs.length ≤ L)
    (h : ∀ q ∈ qs, K*b ≤ q ∧ q*m q ≤ C*T) :
    K*weightedMass m qs ≤ L*C*cost := by
  have hcap := owner_ratio_budget b K (C*T) L qs m hlen h
  have hmul : b*(K*weightedMass m qs) ≤ b*(L*C*cost) := by
    calc
      b*(K*weightedMass m qs) = K*b*weightedMass m qs := by ac_rfl
      _ ≤ L*(C*T) := hcap
      _ = b*(L*C*cost) := by rw [← hcost]; ac_rfl
  by_contra! hlt
  have hbad := Nat.mul_lt_mul_of_pos_left hlt hb
  omega

/-- Sum over the actual owner support, not over independently chosen
endpoints or over duplicated labels as though they were owners. -/
theorem total_tariff (K L : Nat) (bill cost : Nat → Nat) :
    ∀ bs : List Nat, (∀ b ∈ bs, K*bill b ≤ L*cost b) →
    K*weightedMass bill bs ≤ L*weightedMass cost bs
  | [], _ => by simp [weightedMass]
  | b::bs,h => by
    have h₁ := h b (by simp)
    have h₂ := total_tariff K L bill cost bs (fun x hx => h x (by simp [hx]))
    simp only [weightedMass,Nat.mul_add]
    omega

/-- Equality at the ratio threshold is permitted, and dropping the
positive-owner charge is not valid. A synthetic exact scaled control. -/
theorem ratio_boundary : 3*4 ≤ 12 ∧ 12*5 ≤ 60 ∧
    3*4*5 = 60 ∧ ¬ (4*4 ≤ 12) := by decide

#print axioms positive_owner_progression_card
#print axioms owner_ratio_budget
#print axioms scaled_reciprocal_tariff
#print axioms total_tariff
#print axioms ratio_boundary
end Erdos460.OwnerRatioRetirement
