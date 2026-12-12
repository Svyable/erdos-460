import AcquisitionFixedPoint
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Exact real-valued fractional accounting for the actual strict anchored ledger.
No asymptotic supply, cheap allocation, or flow-existence theorem is assumed proved.
The capacity of each positive selected offset is counted once over the full prefix. -/

open scoped BigOperators
namespace Erdos460.RealOwnerFlow
open Erdos460.Acquisition

noncomputable def owners (n : ℕ) (tau : ℕ → ℕ) : Finset ℕ :=
  (costSupport n tau).toFinset

noncomputable def fullCost (n : ℕ) (tau : ℕ → ℕ) : ℝ :=
  ∑ b ∈ owners n tau, (1 : ℝ) / (b : ℝ)

theorem mem_owners {n b : ℕ} {tau : ℕ → ℕ} (h : Ledger n tau) :
    b ∈ owners n tau ↔ b < n ∧ 0 < b ∧ Fresh n tau b := by
  classical
  simp only [owners, List.mem_toFinset, costSupport, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hbn, hb0, ho⟩
    exact ⟨hbn, hb0, (fresh_iff_owner_or_unit h hbn).mpr ho⟩
  · rintro ⟨hbn, hb0, hf⟩
    exact ⟨hbn, hb0, (fresh_iff_owner_or_unit h hbn).mp hf⟩

/-- The full support is the same actual greedy set, including the unit mark. -/
theorem fullCost_eq_greedy {n : ℕ} {tau : ℕ → ℕ} (h : Ledger n tau) :
    fullCost n tau =
      ∑ b ∈ (greedySupport n (Fresh n tau)).toFinset, (1 : ℝ) / (b : ℝ) := by
  unfold fullCost owners
  rw [cost_support_eq h]

/-- Exact cast of the existing rational full cost; no ledger premise is needed. -/
theorem fullCost_eq_ledgerCost (n : ℕ) (tau : ℕ → ℕ) :
    fullCost n tau = (ledgerCost n tau : ℝ) := by
  classical
  have hnd : (costSupport n tau).Nodup := by
    unfold costSupport
    exact List.Pairwise.filter _ List.nodup_range
  unfold fullCost owners ledgerCost harmonic
  rw [List.sum_toFinset _ hnd, Rat.cast_list_sum, List.map_map]
  simp only [Function.comp_def, Rat.cast_div, Rat.cast_one,
    Rat.ofInt_eq_cast, Int.ofNat_eq_natCast, Int.cast_natCast, Rat.cast_natCast]

/-- The original rational bounded-subsequence witness keeps its exact endpoint. -/
theorem bounded_witness_real {n C : ℕ} {tau : ℕ → ℕ}
    (hbad : ¬ Rat.ofInt (Int.ofNat C) ≤ ledgerCost n tau) :
    fullCost n tau < (C : ℝ) := by
  have hq : ledgerCost n tau < (C : ℚ) := by
    simpa only [Rat.ofInt_eq_cast, Int.ofNat_eq_natCast, Int.cast_natCast]
      using lt_of_not_ge hbad
  rw [fullCost_eq_ledgerCost]
  exact_mod_cast hq

/-- Legal owners are actual earlier positive selected offsets, not prime labels. -/
def Legal (n : ℕ) (tau : ℕ → ℕ) (d b : ℕ) : Prop :=
  0 < b ∧ b < d ∧ ∃ q, Prime q ∧ tau q = b ∧ q ∣ n-d

theorem legal_mem_owners {n d b : ℕ} {tau : ℕ → ℕ}
    (h : Ledger n tau) (hd : d < n) (hb : Legal n tau d b) :
    b ∈ owners n tau := by
  obtain ⟨hb0, hbd, q, hq, hqb, _⟩ := hb
  have hbn : b < n := lt_trans hbd hd
  have hf := ((ledger_to_schedule h).owns q hq b hbn).mp hqb
  exact (mem_owners h).mpr ⟨hbn, hb0, hf.1⟩

/-- Seed-free delayed occurrences have a positive actual earlier owner. -/
theorem delayed_row_has_legal_owner {n d p : ℕ} {tau : ℕ → ℕ}
    (h : Ledger n tau) (hd : d < n) (hp : Prime p)
    (hpd : p ∣ n-d) (hlate : d < tau p)
    (hseed : Nat.Coprime n (n-d)) :
    ∃ b, b ∈ owners n tau ∧ Legal n tau d b := by
  obtain ⟨q, hq, _, hqd, hqt⟩ := delayed_predecessor h hd hp hpd hlate
  have hqn : tau q < n := lt_trans hqt hd
  have hpos : 0 < tau q := by
    by_contra hnot
    have hz : tau q = 0 := by omega
    have hdiv := h.incidence q hq hqn
    rw [hz, Nat.sub_zero] at hdiv
    exact Nat.not_coprime_of_dvd_of_dvd hq.1 hdiv hqd hseed
  have hlegal : Legal n tau d (tau q) := ⟨hpos, hqt, q, hq, rfl, hqd⟩
  exact ⟨tau q, legal_mem_owners h hd hlegal, hlegal⟩

section FiniteAccounting
variable {ι : Type*}

def load (R : Finset ι) (f : ι → ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ i ∈ R, f i b

def excess (R : Finset ι) (O : Finset ℕ)
    (f : ι → ℕ → ℝ) (cap : ℕ → ℝ) : ℝ :=
  ∑ b ∈ O, max 0 (load R f b - cap b)

/-- Fractional mass cannot evade a complete owner cut.
Support outside U must be zero for every row in T. -/
theorem fractional_cut (R T : Finset ι) (O U : Finset ℕ)
    (w : ι → ℝ) (f : ι → ℕ → ℝ) (cap : ℕ → ℝ)
    (hT : T ⊆ R) (hU : U ⊆ O)
    (hnonneg : ∀ i ∈ R, ∀ b ∈ O, 0 ≤ f i b)
    (hconserve : ∀ i ∈ R, w i = ∑ b ∈ O, f i b)
    (hclosed : ∀ i ∈ T, ∀ b ∈ O, b ∉ U → f i b = 0) :
    max 0 ((∑ i ∈ T, w i) - ∑ b ∈ U, cap b) ≤ excess R O f cap := by
  have hrestrict : ∀ i ∈ T, w i = ∑ b ∈ U, f i b := by
    intro i hi
    rw [hconserve i (hT hi)]
    exact (Finset.sum_subset hU (fun b hb hbu => hclosed i hi b hb hbu)).symm
  have hmass : (∑ i ∈ T, w i) ≤ ∑ b ∈ U, load R f b := by
    calc
      (∑ i ∈ T, w i) = ∑ i ∈ T, ∑ b ∈ U, f i b :=
        Finset.sum_congr rfl hrestrict
      _ = ∑ b ∈ U, ∑ i ∈ T, f i b := Finset.sum_comm
      _ ≤ ∑ b ∈ U, load R f b := by
        apply Finset.sum_le_sum
        intro b hb
        exact Finset.sum_le_sum_of_subset_of_nonneg hT
          (fun i hi _ => hnonneg i hi b (hU hb))
  have hcharge : (∑ b ∈ U, load R f b) ≤
      (∑ b ∈ U, cap b) + ∑ b ∈ U, max 0 (load R f b - cap b) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    have hh := le_max_right (0 : ℝ) (load R f b - cap b)
    linarith
  have hrest : (∑ b ∈ U, max 0 (load R f b - cap b)) ≤ excess R O f cap :=
    Finset.sum_le_sum_of_subset_of_nonneg hU (fun b _ _ => le_max_left _ _)
  have hz : (0 : ℝ) ≤ excess R O f cap :=
    Finset.sum_nonneg (fun b _ => le_max_left _ _)
  exact max_le hz (by linarith)

/-- All actual legal owners of each trapped row belong to U.
One arbitrary chosen blocker is insufficient for this hypothesis. -/
theorem actual_fractional_cut {n : ℕ} {tau : ℕ → ℕ}
    (R T : Finset ι) (U : Finset ℕ) (d : ι → ℕ)
    (w : ι → ℝ) (f : ι → ℕ → ℝ) (cap : ℕ → ℝ)
    (hT : T ⊆ R) (hU : U ⊆ owners n tau)
    (hnonneg : ∀ i ∈ R, ∀ b ∈ owners n tau, 0 ≤ f i b)
    (hconserve : ∀ i ∈ R, w i = ∑ b ∈ owners n tau, f i b)
    (hsupport : ∀ i ∈ R, ∀ b ∈ owners n tau,
      ¬ Legal n tau (d i) b → f i b = 0)
    (hcomplete : ∀ i ∈ T, ∀ b, Legal n tau (d i) b → b ∈ U) :
    max 0 ((∑ i ∈ T, w i) - ∑ b ∈ U, cap b) ≤
      excess R (owners n tau) f cap := by
  apply fractional_cut R T (owners n tau) U w f cap hT hU hnonneg hconserve
  intro i hi b hb hbu
  apply hsupport i (hT hi) b hb
  intro hlegal
  exact hbu (hcomplete i hi b hlegal)

/-- The global capacity is K times the full strict cost at this endpoint. -/
theorem total_capacity {n : ℕ} {tau : ℕ → ℕ} (K : ℝ) :
    (∑ b ∈ owners n tau, K / (b : ℝ)) = K * fullCost n tau := by
  simp only [fullCost, Finset.mul_sum, div_eq_mul_inv, one_mul]

theorem full_budget {n : ℕ} {tau : ℕ → ℕ}
    (R : Finset ι) (w : ι → ℝ) (f : ι → ℕ → ℝ) (K : ℝ)
    (hnonneg : ∀ i ∈ R, ∀ b ∈ owners n tau, 0 ≤ f i b)
    (hconserve : ∀ i ∈ R, w i = ∑ b ∈ owners n tau, f i b) :
    (∑ i ∈ R, w i) ≤ K * fullCost n tau +
      excess R (owners n tau) f (fun b => K / (b : ℝ)) := by
  have hc := fractional_cut R R (owners n tau) (owners n tau) w f
    (fun b => K / (b : ℝ)) (fun _ hi => hi) (fun _ hb => hb)
    hnonneg hconserve (fun _ _ _ hb hnot => False.elim (hnot hb))
  rw [total_capacity K] at hc
  have hl := le_max_right (0 : ℝ) ((∑ i ∈ R, w i) - K * fullCost n tau)
  linarith

/-- Quantitative cost consequence at one endpoint, for arbitrary real weights. -/
theorem cost_lower_bound {n : ℕ} {tau : ℕ → ℕ}
    (R : Finset ι) (w : ι → ℝ) (f : ι → ℕ → ℝ) (K D E : ℝ)
    (hK : 0 < K)
    (hnonneg : ∀ i ∈ R, ∀ b ∈ owners n tau, 0 ≤ f i b)
    (hconserve : ∀ i ∈ R, w i = ∑ b ∈ owners n tau, f i b)
    (hsupply : D ≤ ∑ i ∈ R, w i)
    (hexcess : excess R (owners n tau) f (fun b => K / (b : ℝ)) ≤ E) :
    (D-E)/K ≤ fullCost n tau := by
  apply (div_le_iff₀ hK).mpr
  have hb := full_budget R w f K hnonneg hconserve
  nlinarith

/-- The supply and a small-excess allocation must concern this SAME endpoint.
This proves an implication; it supplies neither of those analytic inputs. -/
theorem same_endpoint_obstruction {n : ℕ} {tau : ℕ → ℕ}
    (R : Finset ι) (w : ι → ℝ) (f : ι → ℕ → ℝ) (K C D E : ℝ)
    (hK : 0 ≤ K) (hcost : fullCost n tau ≤ C)
    (hnonneg : ∀ i ∈ R, ∀ b ∈ owners n tau, 0 ≤ f i b)
    (hconserve : ∀ i ∈ R, w i = ∑ b ∈ owners n tau, f i b)
    (hsupply : D ≤ ∑ i ∈ R, w i)
    (hexcess : excess R (owners n tau) f (fun b => K / (b : ℝ)) ≤ E)
    (hgap : K*C+E < D) : False := by
  have hb := full_budget R w f K hnonneg hconserve
  have hcap := mul_le_mul_of_nonneg_left hcost hK
  linarith

end FiniteAccounting

#print axioms mem_owners
#print axioms fullCost_eq_greedy
#print axioms fullCost_eq_ledgerCost
#print axioms bounded_witness_real
#print axioms legal_mem_owners
#print axioms delayed_row_has_legal_owner
#print axioms fractional_cut
#print axioms actual_fractional_cut
#print axioms total_capacity
#print axioms full_budget
#print axioms cost_lower_bound
#print axioms same_endpoint_obstruction
end Erdos460.RealOwnerFlow
