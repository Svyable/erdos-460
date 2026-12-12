import OwnerWheelThirtyBridge
import Mathlib.Tactic.IntervalCases

set_option warningAsError true

namespace Erdos460.HalfRough

private def wheelMaskDecidable (b p : ℕ) : Decidable (WheelMask b p) := by
  unfold WheelMask
  infer_instance

instance (b p : ℕ) : Decidable (WheelMask b p) := wheelMaskDecidable b p

/-!
A second, independent local wheel.  For n divisible by 30, a positive
anchor-eligible owner b is coprime to 30.  Every quarter-rough rejection
a = b + 2*p above 20 yields an odd prime p such that neither p nor
b + 2*p is divisible by 3 or 5.  Exactly three classes of p mod 30
survive.  Consequently each owner has at most three such hits per
60 consecutive offsets.  The constant 3 is sharp for real greedy
rejections (n = 51360, owner 1, hits 23, 47, 59).
-/

/-- Exactly three allowed classes modulo 30, for every owner coprime to 15. -/
theorem wheelMask_residue_count (b : ℕ)
    (hb3 : b % 3 ≠ 0) (hb5 : b % 5 ≠ 0) :
    ((Finset.range 30).filter (fun r => WheelMask (b % 15) r)).card = 3 := by
  classical
  have htable (k : ℕ) (hk : k < 15)
      (hk3 : k % 3 ≠ 0) (hk5 : k % 5 ≠ 0) :
      ((Finset.range 30).filter (fun r => WheelMask k r)).card = 3 := by
    interval_cases k <;> norm_num at hk3 hk5 <;> try decide
  exact htable (b % 15) (by omega) (by omega) (by omega)

/-- A 30-divisible endpoint permits at most three hits per 60-offset
window, on each genuine owner fibre.  No sieve or equidistribution
hypothesis is needed. -/
theorem owner_interval_capacity_thirty {n b L U : ℕ} (A : Finset ℕ)
    (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (hn5 : 5 ∣ n)
    (hb2 : ¬ 2 ∣ b) (hb3 : b % 3 ≠ 0) (hb5 : b % 5 ≠ 0)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧ 20 ≤ a ∧
      ∃ p, OwnerTarget n b p ∧ a = b + 2*p) :
    A.card ≤ 3 * ((U-L)/60 + 1) := by
  classical
  let W := (Finset.range 30).filter (fun r => WheelMask (b % 15) r)
  have hW : W.card = 3 := wheelMask_residue_count b hb3 hb5
  calc
    A.card ≤ ((Finset.range ((U-L)/60+1)).product W).card := by
      apply Finset.card_le_card_of_injOn
        (fun a => ((a-L)/60, ((a-b)/2)%30))
      · intro a ha
        obtain ⟨hal, hau, ha20, p, hpt, rfl⟩ := hA a ha
        have hp : ((b+2*p)-b)/2 = p := by omega
        change ((b+2*p-L)/60, ((b+2*p-b)/2)%30) ∈
          (Finset.range ((U-L)/60+1)).product W
        apply Finset.mem_product.mpr
        refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
        change ((b+2*p-b)/2)%30 ∈
          (Finset.range 30).filter (fun r => WheelMask (b%15) r)
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
        rw [hp]
        exact (wheelMask_mod b p).mp
          (owner_wheel_thirty hpt hn2 hn3 hn5 hb2 (by omega))
      · intro a ha c hc hac
        obtain ⟨hal, hau, _, p, _, hap⟩ := hA a ha
        obtain ⟨hcl, hcu, _, r, _, hcr⟩ := hA c hc
        have hq : (a-L)/60 = (c-L)/60 := congrArg Prod.fst hac
        have hm : ((a-b)/2)%30 = ((c-b)/2)%30 :=
          congrArg Prod.snd hac
        have hm' : p%30 = r%30 := by
          have hp : (a-b)/2 = p := by omega
          have hr : (c-b)/2 = r := by omega
          simpa only [hp, hr] using hm
        omega
    _ = 3 * ((U-L)/60+1) := by
      simp [Finset.card_product, hW, Nat.mul_comm]

/-- The three permitted lanes really occur simultaneously for the
same owner, in a single period of 60. -/
private theorem quarter_51360_23 : Quarter 51360 23 := by
  intro p hp hpd
  by_contra hbad
  have hge : 2 ≤ p := hp.two_le
  have hmax : p ≤ 5 := by omega
  interval_cases p <;> norm_num at hp hpd <;> omega

private theorem quarter_51360_47 : Quarter 51360 47 := by
  intro p hp hpd
  by_contra hbad
  have hge : 2 ≤ p := hp.two_le
  have hmax : p ≤ 11 := by omega
  interval_cases p <;> norm_num at hp hpd <;> omega

private theorem quarter_51360_59 : Quarter 51360 59 := by
  intro p hp hpd
  by_contra hbad
  have hge : 2 ≤ p := hp.two_le
  have hmax : p ≤ 14 := by omega
  interval_cases p <;> norm_num at hp hpd <;> omega

theorem owner_three_hits_sharp :
    OwnerTarget 51360 1 11 ∧
    OwnerTarget 51360 1 23 ∧
    OwnerTarget 51360 1 29 := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by norm_num, by norm_num,
      by norm_num, quarter_51360_23⟩
  · exact ⟨by decide, by norm_num, by norm_num,
      by norm_num, quarter_51360_47⟩
  · exact ⟨by decide, by norm_num, by norm_num,
      by norm_num, quarter_51360_59⟩

/-- Same 3-in-60 bound for an actually selected anchored owner, without
any separate coprimality hypotheses on b. -/
theorem greedy_owner_interval_capacity_thirty {n b L U : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (hb : B b) (A : Finset ℕ)
    (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (hn5 : 5 ∣ n)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧ 20 ≤ a ∧
      ∃ p, OwnerTarget n b p ∧ a = b + 2*p) :
    A.card ≤ 3 * ((U-L)/60+1) := by
  have hb2 : ¬ 2 ∣ b :=
    selected_owner_avoids_prime hG hb Nat.prime_two hn2
  have hb3 : b % 3 ≠ 0 := by
    simpa only [Nat.dvd_iff_mod_eq_zero] using
      (selected_owner_avoids_prime hG hb (by decide : Nat.Prime 3) hn3)
  have hb5 : b % 5 ≠ 0 := by
    simpa only [Nat.dvd_iff_mod_eq_zero] using
      (selected_owner_avoids_prime hG hb (by decide : Nat.Prime 5) hn5)
  exact owner_interval_capacity_thirty A hn2 hn3 hn5 hb2 hb3 hb5 hA

#print axioms selected_owner_avoids_prime
#print axioms greedy_owner_interval_capacity_thirty
#print axioms wheelMask_mod
#print axioms wheelMask_residue_count
#print axioms owner_wheel_thirty
#print axioms owner_interval_capacity_thirty
#print axioms owner_three_hits_sharp
#print axioms greedy_three_hits_sharp

end Erdos460.HalfRough
