import FarOwnerTariff
import OwnerExcessSieveCore

/-! Actual owner bit budgets and weighted far-label transfer.
The per-label incidence bound remains an explicit hypothesis. The resource
budget is derived from distinct actual prime divisors of the owner's mark. -/
namespace Erdos460.WeightedOwnerBudget
open Erdos460.Acquisition Erdos460.SeedRetirement Erdos460.FarOwnerTariff
open OwnerExcessSieve460

theorem prime_labels_pairwise_coprime :
    ∀ qs : List Nat, qs.Nodup → (∀ q ∈ qs, Prime q) →
      PairwiseCoprime qs
  | [], _, _ => trivial
  | q::qs, hn, hp => by
    have hn' := List.nodup_cons.mp hn
    refine ⟨?_,prime_labels_pairwise_coprime qs hn'.2
      (fun r hr => hp r (by simp [hr]))⟩
    intro r hr
    apply prime_coprime_distinct (hp q (by simp)) (hp r (by simp [hr]))
    intro he
    subst r
    exact hn'.1 hr

theorem pow_weightedMass_le_product (ell : Nat → Nat) :
    ∀ qs : List Nat, (∀ q ∈ qs, 2^(ell q) ≤ q) →
      2^(weightedMass ell qs) ≤ prodNat qs
  | [], _ => by simp [weightedMass,prodNat]
  | q::qs, h => by
    have hq := h q (by simp)
    have hs := pow_weightedMass_le_product ell qs (fun r hr => h r (by simp [hr]))
    simpa only [weightedMass,prodNat,Nat.pow_add] using Nat.mul_le_mul hq hs

/-- No multiplicity cap is assumed: the sum of the binary sizes of all
distinct actual labels at b is paid by the one integer n-b. -/
theorem actual_owner_binary_budget {n b : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : b < n) (qs : List Nat) (hn : qs.Nodup)
    (hq : ∀ q ∈ qs, Prime q ∧ tau q = b) :
    weightedMass Nat.log2 qs ≤ Nat.log2 (n-b) := by
  have hp : ∀ q ∈ qs, Prime q := fun q hq' => (hq q hq').1
  have hd : ∀ q ∈ qs, q ∣ n-b := by
    intro q hqm
    obtain ⟨hpq,ho⟩ := hq q hqm
    have hx := h.incidence q hpq (by omega)
    simpa only [ho] using hx
  have hprod : prodNat qs ≤ n-b :=
    prodNat_le_of_pairwise_coprime (by omega) hd
      (prime_labels_pairwise_coprime qs hn hp)
  have hpow := pow_weightedMass_le_product Nat.log2 qs (by
    intro q hqm
    exact Nat.log2_self_le (by have := (hp q hqm).1; omega))
  exact (Nat.le_log2 (by omega : n-b ≠ 0)).mpr (Nat.le_trans hpow hprod)

theorem actual_owner_global_binary_budget {n b : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hb : b < n) (qs : List Nat) (hn : qs.Nodup)
    (hq : ∀ q ∈ qs, Prime q ∧ tau q = b) :
    weightedMass Nat.log2 qs ≤ Nat.log2 n := by
  have hx := actual_owner_binary_budget h hb qs hn hq
  have hp := (Nat.le_log2 (by omega : n-b ≠ 0)).mp hx
  exact (Nat.le_log2 (by omega : n ≠ 0)).mpr
    (Nat.le_trans hp (Nat.sub_le n b))

/-- Cross multiplication transfers a label with resource ell to its
actual owner. Multiplying the far condition by the mass retains ell. -/
theorem scaled_resource_label {b q ell T S L w m : Nat}
    (hb : 0 < b) (hfar : T*b ≤ q*ell) (hinc : q*m ≤ L*S)
    (hrec : b*w = S) : T*m ≤ (L*ell)*w := by
  have hx : b*(T*m) ≤ b*((L*ell)*w) := by
    calc
      b*(T*m) = (T*b)*m := by ac_rfl
      _ ≤ (q*ell)*m := Nat.mul_le_mul_right m hfar
      _ = ell*(q*m) := by ac_rfl
      _ ≤ ell*(L*S) := Nat.mul_le_mul_left ell hinc
      _ = b*((L*ell)*w) := by rw [← hrec]; ac_rfl
  exact Nat.le_of_mul_le_mul_left hx hb

/-- The uniform label-count cap is replaced by a sum of label resources.
All repeated row incidences may already be aggregated in mass b q. -/
theorem scaled_resource_owner_tariff
    (owners : List Nat) (pool : Nat → List Nat)
    (mass : Nat → Nat → Nat) (ell w : Nat → Nat) (T B L S : Nat)
    (howner : ∀ b ∈ owners, 0 < b ∧ b*w b = S)
    (hbudget : ∀ b ∈ owners, weightedMass ell (pool b) ≤ B)
    (hfar : ∀ b ∈ owners, ∀ q ∈ pool b, T*b ≤ q*ell q)
    (hinc : ∀ b ∈ owners, ∀ q ∈ pool b, q*mass b q ≤ L*S) :
    T*weightedMass (fun b => weightedMass (mass b) (pool b)) owners
      ≤ (L*B)*weightedMass w owners := by
  have hfiber : ∀ b ∈ owners,
      T*weightedMass (mass b) (pool b) ≤ (L*B)*w b := by
    intro b hb
    have hm := weighted_mass_mono (fun q => T*mass b q)
      (fun q => (L*w b)*ell q) (pool b) (by
        intro q hq
        have hx := scaled_resource_label (howner b hb).1
          (hfar b hb q hq) (hinc b hb q hq) (howner b hb).2
        calc
          T*mass b q ≤ (L*ell q)*w b := hx
          _ = (L*w b)*ell q := by ac_rfl)
    rw [weighted_mass_scale,weighted_mass_scale] at hm
    calc
      T*weightedMass (mass b) (pool b) ≤ (L*w b)*weightedMass ell (pool b) := hm
      _ ≤ (L*w b)*B := Nat.mul_le_mul_left _ (hbudget b hb)
      _ = (L*B)*w b := by ac_rfl
  have ht := weighted_mass_mono
    (fun b => T*weightedMass (mass b) (pool b))
    (fun b => (L*B)*w b) owners hfiber
  simpa only [weighted_mass_scale] using ht

/-- Specialization to the full strict positive costSupport of ONE actual
ledger. No density, arbitrary owner assignment, or hypothesized fiber cap
enters. The incidence bound and far threshold are the remaining inputs. -/
theorem actual_owner_resource_tariff {n : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (pool : Nat → List Nat)
    (mass : Nat → Nat → Nat) (w : Nat → Nat) (T L S : Nat)
    (hrec : ∀ b ∈ costSupport n tau, b*w b = S)
    (hnd : ∀ b ∈ costSupport n tau, (pool b).Nodup)
    (hpool : ∀ b ∈ costSupport n tau, ∀ q ∈ pool b, Prime q ∧ tau q = b)
    (hfar : ∀ b ∈ costSupport n tau, ∀ q ∈ pool b, T*b ≤ q*Nat.log2 q)
    (hinc : ∀ b ∈ costSupport n tau, ∀ q ∈ pool b, q*mass b q ≤ L*S) :
    T*weightedMass (fun b => weightedMass (mass b) (pool b)) (costSupport n tau)
      ≤ (L*Nat.log2 n)*weightedMass w (costSupport n tau) := by
  have hs : ∀ b ∈ costSupport n tau, 0 < b ∧ b < n := by
    intro b hb
    unfold costSupport at hb
    obtain ⟨hbn,hpos⟩ := List.mem_filter.mp hb
    simp only [decide_eq_true_eq] at hpos
    exact ⟨hpos.1,List.mem_range.mp hbn⟩
  exact scaled_resource_owner_tariff (costSupport n tau) pool mass Nat.log2 w
    T (Nat.log2 n) L S (fun b hb => ⟨(hs b hb).1,hrec b hb⟩)
    (fun b hb => actual_owner_global_binary_budget h (hs b hb).2
      (pool b) (hnd b hb) (hpool b hb)) hfar hinc

/-- Distinctness is indispensable even when every listed prime divides
the owner mark: the repeated label [2,2] overspends the mark 2. -/
theorem duplicate_label_falsifier :
    weightedMass Nat.log2 [2,2] > Nat.log2 2 := by decide

/-- Empty owner fibers have exactly zero budget; mixed binary sizes are
retained, rather than replaced by a uniform count. -/
theorem binary_budget_controls :
    weightedMass Nat.log2 [] = 0 ∧
    weightedMass Nat.log2 [7,17] = Nat.log2 (7*17) := by decide

#print axioms prime_labels_pairwise_coprime
#print axioms pow_weightedMass_le_product
#print axioms actual_owner_binary_budget
#print axioms actual_owner_global_binary_budget
#print axioms scaled_resource_label
#print axioms scaled_resource_owner_tariff
#print axioms actual_owner_resource_tariff
#print axioms duplicate_label_falsifier
#print axioms binary_budget_controls

end Erdos460.WeightedOwnerBudget
