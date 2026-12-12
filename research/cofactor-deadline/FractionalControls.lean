import FractionalSupport
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Erdos460.FractionalControls
open Erdos460.Acquisition Erdos460.DeadlineEnvelope Erdos460.ExactQuestions
open Erdos460.DeadlineSupport Erdos460.DeadlineMass Erdos460.DeadlinePacking
open Erdos460.FractionalSupport

private def n : Nat := 21409

private def primeTest (p : Nat) : Bool :=
  decide (1 < p) && (List.range (p+1)).all
    (fun d => decide (d ∣ p → d = 1 ∨ d = p))

private theorem primeTest_sound {p : Nat} (h : primeTest p = true) : Prime p := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1,?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by have := h.1; omega : 0 < p) hd
  exact h.2 d (List.mem_range.mpr (by omega)) hd

private theorem p2 : Prime 2 := primeTest_sound (by decide)
private theorem p3 : Prime 3 := primeTest_sound (by decide)
private theorem p5 : Prime 5 := primeTest_sound (by decide)
private theorem p7 : Prime 7 := primeTest_sound (by decide)
private theorem p11 : Prime 11 := primeTest_sound (by decide)
private theorem p13 : Prime 13 := primeTest_sound (by decide)

private theorem clean2 : CleanExcept n (Candidate n) 2 1 := by
  refine ⟨⟨by decide,by decide,by decide⟩,p2,by decide,?_⟩
  intro q _ _ _ a ha hlt
  omega
private theorem clean3 : CleanExcept n (Candidate n) 3 1 := by
  refine ⟨⟨by decide,by decide,by decide⟩,p3,by decide,?_⟩
  intro q _ _ _ a ha hlt
  omega

/-- A small finite obstruction table checks *all* earlier divisors,
not just a supplied list of prime factors. -/
private theorem priorTable :
    ∀ b : Fin 25, b.val = 14 ∨ b.val = 24 →
    ∀ p e : Fin 25, 1 < p.val → 0 < e.val → e.val < b.val →
    p.val ∣ n-b.val → p.val ∣ n-e.val →
      (2 ≠ p.val ∧ 1 < e.val ∧ 2 ∣ n-e.val) ∨
      (3 ≠ p.val ∧ 1 < e.val ∧ 3 ∣ n-e.val) ∨
      (11 ≠ p.val ∧ 3 < e.val ∧ 11 ∣ n-e.val) := by decide +kernel

theorem upper_14_24 {b : Nat} (hb : b = 14 ∨ b = 24) :
    deadlineUpper n 1 b := by
  have hc : Candidate n b := by
    rcases hb with h | h <;> subst b <;> exact ⟨by decide,by decide,by decide⟩
  change Pruned n (Candidate n) b
  refine ⟨hc,hc,?_⟩
  intro p hp hpb e heb hclean
  have he := hclean.1.1
  have hpe := hclean.2.2.1
  have hbn := hc.2.1
  have hg := Nat.dvd_sub hpe hpb
  rw [show n-e-(n-b)=b-e by omega] at hg
  have hpl := Nat.le_of_dvd (by omega : 0 < b-e) hg
  have hpb' := hp.1
  have h := priorTable ⟨b,by omega⟩ hb ⟨p,by omega⟩ ⟨e,by omega⟩
    hpb' he heb hpb hpe
  rcases h with h | h | h
  · exact hclean.2.2.2 2 p2 h.1 h.2.2 1 (by decide) h.2.1
      ⟨by decide,by decide,by decide⟩ (by decide)
  · exact hclean.2.2.2 3 p3 h.1 h.2.2 1 (by decide) h.2.1
      ⟨by decide,by decide,by decide⟩ (by decide)
  · exact hclean.2.2.2 11 p11 h.1 h.2.2 3 (by decide) h.2.1
      ⟨by decide,by decide,by decide⟩ (by decide)

private theorem upper24 : deadlineUpper n 1 24 := upper_14_24 (Or.inr rfl)
private theorem upper14 : deadlineUpper n 1 14 := upper_14_24 (Or.inl rfl)

private theorem not_baseline24 : ¬ baseline n 24 := by
  intro h
  exact h.2.2 5 p5 (by decide) 14 (by decide) (by decide) upper14 (by decide)
private theorem not_baseline38 : ¬ baseline n 38 := by
  intro h
  exact h.2.2 7 p7 (by decide) 24 (by decide) (by decide) upper24 (by decide)
private theorem not_baseline50 : ¬ baseline n 50 := by
  intro h
  exact h.2.2 13 p13 (by decide) 24 (by decide) (by decide) upper24 (by decide)

private theorem upper_no_small {a : Nat} (h : deadlineUpper n 1 a) (ha : 1 < a) :
    ¬ 2 ∣ n-a ∧ ¬ 3 ∣ n-a := by
  change Pruned n (Candidate n) a at h
  exact ⟨fun hp => h.2.2 2 p2 hp 1 ha clean2,
    fun hp => h.2.2 3 p3 hp 1 ha clean3⟩

private theorem rowTable :
    ∀ d : Fin 51, d.val = 38 ∨ d.val = 50 →
    ∀ a : Fin 51, 0 < a.val → a.val ≤ d.val →
    (a.val = d.val ∨ ¬ Nat.Coprime (n-d.val) (n-a.val)) →
    (a.val ≤ 1 ∨ (¬ 2 ∣ n-a.val ∧ ¬ 3 ∣ n-a.val)) →
    a.val = 24 ∨ a.val = d.val := by decide +kernel

private theorem support_subset {d a : Nat} (hd : d = 38 ∨ d = 50)
    (h : RowSupport n (deadlineUpper n 1) d a) : a = 24 ∨ a = d := by
  have ha : a ≤ 1 ∨ (¬ 2 ∣ n-a ∧ ¬ 3 ∣ n-a) := by
    by_cases hl : a ≤ 1
    · exact Or.inl hl
    · exact Or.inr (upper_no_small h.2.2.2.1 (by omega))
  exact rowTable ⟨d,by omega⟩ hd ⟨a,by have := h.2.2.1; omega⟩
    h.1 h.2.2.1 h.2.2.2.2 ha

def demand38 : WeightedDemand := ⟨Demand.row 38, recip 38⟩
def demand50 : WeightedDemand := ⟨Demand.row 50, (7 : Rat)/456⟩

/-- The two arithmetic supports overlap at 24. This is not a disjoint
packing, but the early shared owner has enough reciprocal capacity. -/
theorem actual_overlap :
    (demand38.demand.ticket n).support 24 ∧
    (demand50.demand.ticket n).support 24 := by
  constructor
  · exact ⟨by decide,by decide,by decide,upper24,Or.inr (by decide)⟩
  · exact ⟨by decide,by decide,by decide,upper24,Or.inr (by decide)⟩

private theorem sum_credits : recip 38 + (7 : Rat)/456 = recip 24 := by decide +kernel
private theorem credit50_le : (7 : Rat)/456 ≤ recip 50 := by decide +kernel
private theorem credit50_nonneg : 0 ≤ (7 : Rat)/456 := by decide +kernel

theorem overlapping_fractional_certificate :
    ValidFractional n [demand38,demand50] := by
  classical
  constructor
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨⟨⟨by decide,by decide,by decide⟩,by decide⟩,recip_nonnegative 38⟩
    · exact ⟨⟨⟨by decide,by decide,by decide⟩,by decide⟩,credit50_nonneg⟩
  · intro a ha han hu
    change contribution (demand38.charge n) a +
      (contribution (demand50.charge n) a + 0) ≤ residualCap (baseline n) a
    rw [Rat.add_zero]
    by_cases h38 : RowSupport n (deadlineUpper n 1) 38 a
    · have hcases := support_subset (Or.inl rfl) h38
      by_cases h50 : RowSupport n (deadlineUpper n 1) 50 a
      · have hcases' := support_subset (Or.inr rfl) h50
        have he : a = 24 := by omega
        subst a
        simp [contribution,WeightedDemand.charge,demand38,demand50,Demand.ticket,
          h38,h50,residualCap,not_baseline24,sum_credits]
      · rcases hcases with rfl | rfl
        · simpa [contribution,WeightedDemand.charge,demand38,demand50,Demand.ticket,
            h38,h50,residualCap,not_baseline24,Rat.add_zero] using
            (recip_decreasing (by decide : 0 < 24) (by decide : 24 ≤ 38))
        · simp [contribution,WeightedDemand.charge,demand38,demand50,Demand.ticket,
            h38,h50,residualCap,not_baseline38,Rat.add_zero]
    · by_cases h50 : RowSupport n (deadlineUpper n 1) 50 a
      · rcases support_subset (Or.inr rfl) h50 with rfl | rfl
        · have hh : (7 : Rat)/456 ≤ recip 24 :=
            Rat.le_trans credit50_le (recip_decreasing (by decide) (by decide : 24 ≤ 50))
          simpa [contribution,WeightedDemand.charge,demand38,demand50,Demand.ticket,
            h38,h50,residualCap,not_baseline24,Rat.zero_add] using hh
        · simpa [contribution,WeightedDemand.charge,demand38,demand50,Demand.ticket,
            h38,h50,residualCap,not_baseline50,Rat.zero_add] using credit50_le
      · simp only [contribution,WeightedDemand.charge,demand38,demand50,Demand.ticket,
          h38,h50,ite_false,Rat.zero_add]
        unfold residualCap
        split
        · decide
        · exact recip_nonnegative a

theorem fractional_strict_gain :
    deadlineT n 1 + recip 24 ≤ S n := by
  have h := arithmetic_fractional_bonus overlapping_fractional_certificate
  change deadlineT n 1 + (recip 38 + ((7 : Rat)/456 + 0)) ≤ S n at h
  rwa [Rat.add_zero,sum_credits] at h

theorem strict_two_ticket_improvement :
    recip 38 < fractionalCredit [demand38,demand50] ∧
    recip 50 < fractionalCredit [demand38,demand50] := by decide +kernel

/-- Charging both unscaled deadlines would overload the shared row. -/
theorem full_credit_overload : recip 24 < recip 38 + recip 50 := by decide +kernel

#print axioms upper_14_24
#print axioms actual_overlap
#print axioms overlapping_fractional_certificate
#print axioms fractional_strict_gain
#print axioms strict_two_ticket_improvement
#print axioms full_credit_overload

def fullDemand50 : WeightedDemand := ⟨Demand.row 50,recip 50⟩

theorem unscaled_pair_not_valid :
    ¬ ValidFractional n [demand38,fullDemand50] := by
  classical
  intro h
  have hc := h.2 24 (by decide) (by decide) upper24
  have h38 : RowSupport n (deadlineUpper n 1) 38 24 := actual_overlap.1
  have h50 : RowSupport n (deadlineUpper n 1) 50 24 := actual_overlap.2
  change contribution (demand38.charge n) 24 +
    (contribution (fullDemand50.charge n) 24 + 0) ≤ residualCap (baseline n) 24 at hc
  simp [contribution,WeightedDemand.charge,demand38,fullDemand50,Demand.ticket,
    h38,h50,residualCap,not_baseline24,Rat.add_zero] at hc
  exact (Rat.lt_iff_le_and_not_ge.mp full_credit_overload).2 hc

#print axioms unscaled_pair_not_valid

end Erdos460.FractionalControls
