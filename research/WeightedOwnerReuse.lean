import SeedRetirement

namespace Erdos460.WeightedOwnerReuse
open Erdos460.Acquisition Erdos460.SeedRetirement

/-! Finite pieces for the same-endpoint weighted cover in #170.
The blocker is an actual positive owner. No density transfer is used. -/

/-- Every legal blocker hits its own positive progression, with no zero row. -/
theorem actual_owner_gap {n q d : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hq : Prime q) (hd : d < n)
    (he : tau q < d) (hdiv : q ∣ n-d) :
    q ∣ d-tau q := by
  have ho := h.incidence q hq (by omega)
  have hg := Nat.dvd_sub ho hdiv
  rwa [show n-tau q-(n-d) = d-tau q by omega] at hg

/-- The same progression count works for a positive owner after translation.
The row cap counts offsets, NOT distinct targets or distinct owners. -/
theorem actual_owner_hit_card {n q H : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hq : Prime q) (hH : H < n) (hb : tau q ≤ H)
    {ds : List Nat} (hn : ds.Nodup)
    (hs : ∀ d ∈ ds, tau q < d ∧ d ≤ H ∧ q ∣ n-d) :
    ds.length ≤ (H-tau q)/q := by
  let f := fun d : Nat => d-tau q
  have hnd : (ds.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hn)
    intro a b ha hb' hne he
    have ha' := hs a ha
    have hb'' := hs b hb'
    dsimp [f] at he
    exact hne (by omega)
  have hinc := h.incidence q hq (by omega : tau q < n)
  have htrans : ∀ d ∈ ds.map f, 0 < d ∧ d ≤ H-tau q ∧ q ∣ (n-tau q)-d := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    obtain ⟨h₁,h₂,h₃⟩ := hs a ha
    dsimp [f]
    refine ⟨by omega,by omega,?_⟩
    rwa [show n-tau q-(a-tau q)=n-a by omega]
  have hc := seed_hit_card (n := n-tau q) (H := H-tau q)
    (q := q) (by have := hq.1; omega) hinc (by omega) hnd htrans
  simpa only [List.length_map] using hc

/-- Scaled row weight bound for a legal label; the per-offset cap must
include every target prime on that offset. -/
theorem actual_owner_weighted_capacity {n q H C : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hq : Prime q) (hH : H < n) (hb : tau q ≤ H)
    {ds : List Nat} (hn : ds.Nodup) (w : Nat → Nat)
    (hs : ∀ d ∈ ds, tau q < d ∧ d ≤ H ∧ q ∣ n-d)
    (hw : ∀ d ∈ ds, w d ≤ C) :
    weightedMass w ds ≤ ((H-tau q)/q)*C :=
  Nat.le_trans (weighted_card_cap w C ds hw)
    (Nat.mul_le_mul_right C (actual_owner_hit_card h hq hH hb hn hs))

/-- A far label cap after clearing common denominators.
If q times its incidence weight is bounded by K and q≥F*b,
the whole owner's incidence, including shared-owner multiplicity, pays
at most one K per label. No injectivity of target owners is required. -/
theorem far_label_budget (F b K : Nat) (w : Nat → Nat) :
    ∀ qs : List Nat,
      (∀ q ∈ qs, F*b ≤ q ∧ q*w q ≤ K) →
      (F*b)*weightedMass w qs ≤ qs.length*K
  | [], _ => by simp [weightedMass]
  | q::qs,h => by
    have hq := h q (by simp)
    have hmul : (F*b)*w q ≤ K :=
      Nat.le_trans (Nat.mul_le_mul_right (w q) hq.1) hq.2
    have ht := far_label_budget F b K w qs
      (fun r hr => h r (by simp [hr]))
    simp only [weightedMass,Nat.mul_add,List.length_cons,Nat.succ_mul]
    omega

/-- Total normalized mass may be bounded by summing reciprocal-owner
tariffs after an explicit integer scaling. This is the exact finite
aggregation, not an assertion that the analytical row bounds hold. -/
theorem aggregate_budget (F K : Nat) (m c : Nat → Nat) :
    ∀ bs : List Nat,
      (∀ b ∈ bs, F*m b ≤ K*c b) →
      F*weightedMass m bs ≤ K*weightedMass c bs
  | [], _ => by simp [weightedMass]
  | b::bs,h => by
    have hb := h b (by simp)
    have ht := aggregate_budget F K m c bs
      (fun a ha => h a (by simp [ha]))
    simp only [weightedMass,Nat.mul_add]
    omega

/-- Exact forced-cut lower bound for any legal assignment. The input
inequality says the cut's forced rows are included in its actual load.
It is separate from a fractional max-flow theorem. -/
theorem cut_load_budget (load cap : Nat → Nat) :
    ∀ bs : List Nat,
      weightedMass load bs ≤ weightedMass cap bs +
        weightedMass (fun b => load b-cap b) bs
  | [] => by simp [weightedMass]
  | b::bs => by
    have ht := cut_load_budget load cap bs
    simp only [weightedMass]
    omega

theorem cut_obstruction (load cap : Nat → Nat) (bs : List Nat) (forced : Nat)
    (hf : forced ≤ weightedMass load bs) :
    forced-weightedMass cap bs ≤ weightedMass (fun b => load b-cap b) bs := by
  have h := cut_load_budget load cap bs
  omega

/-- Inclusion-minimal positive-defect cut: each surviving owner has
a strictly over-capacity marginal. The removal's lost forced mass
is exactly d-d'. All four numbers use one fixed endpoint. -/
theorem marginal_cut {d d' c c' bcap : Nat}
    (hd : d' ≤ d) (hc : c = c'+bcap)
    (hbad : c < d) (hminimal : d' ≤ c') :
    bcap + (d-c) ≤ d-d' := by omega

/-- A shared owner is not two owners: both masses must be billed
to the single capacity. Counts alone miss the forced-cut obstruction. -/
theorem shared_owner_control :
    4 + 4 > (6 : Nat) ∧ 4 ≤ (6 : Nat) ∧ 4 ≤ (6 : Nat) := by decide

#print axioms actual_owner_gap
#print axioms actual_owner_hit_card
#print axioms actual_owner_weighted_capacity
#print axioms far_label_budget
#print axioms aggregate_budget
#print axioms cut_load_budget
#print axioms cut_obstruction
#print axioms marginal_cut
#print axioms shared_owner_control
end Erdos460.WeightedOwnerReuse
