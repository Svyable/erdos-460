import OwnerWheel
import Mathlib.Tactic.IntervalCases

set_option warningAsError true

namespace Erdos460.HalfRough

/-!
A second, independent local wheel.  For n divisible by 30, a positive
anchor-eligible owner b is coprime to 30.  Every quarter-rough rejection
a = b + 2*p above 20 yields an odd prime p such that neither p nor
b + 2*p is divisible by 3 or 5.  Exactly three classes of p mod 30
survive.  Consequently each owner has at most three such hits per
60 consecutive offsets.  The constant 3 is sharp for real greedy
rejections (n = 51360, owner 1, hits 23, 47, 59).
-/

/-- The local 2,3,5-wheel, without asserting primality. -/
def WheelMask (b p : ℕ) : Prop :=
  p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ (b + 2*p) % 3 ≠ 0 ∧
    p % 5 ≠ 0 ∧ (b + 2*p) % 5 ≠ 0

theorem wheelMask_mod (b p : ℕ) :
    WheelMask b p ↔ WheelMask (b % 15) (p % 30) := by
  unfold WheelMask
  omega

/-- Exactly three allowed classes modulo 30, for every owner coprime to 15. -/
theorem wheelMask_residue_count (b : ℕ)
    (hb3 : b % 3 ≠ 0) (hb5 : b % 5 ≠ 0) :
    ((Finset.range 30).filter (fun r => WheelMask (b % 15) r)).card = 3 := by
  classical
  have htable (k : ℕ) (hk : k < 15)
      (hk3 : k % 3 ≠ 0) (hk5 : k % 5 ≠ 0) :
      ((Finset.range 30).filter (fun r => WheelMask k r)).card = 3 := by
    interval_cases k <;> norm_num at hk3 hk5 ⊢ <;> try decide
  exact htable (b % 15) (by omega) (by omega) (by omega)

/-- All actual owner-witness primes live in the 30-wheel palette. -/
theorem owner_wheel_thirty {n b p : ℕ}
    (h : OwnerTarget n b p)
    (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (hn5 : 5 ∣ n)
    (hb2 : ¬ 2 ∣ b) (ha : 20 ≤ b + 2*p) :
    WheelMask b p := by
  obtain ⟨hp, hb, hlt, hdiv, hq⟩ := h
  have hodd : ¬ 2 ∣ p := by
    intro htwo
    have hnb : 2 ∣ n - b := htwo.trans hdiv
    omega
  have hthree := owner_wheel ⟨hp, hb, hlt, hdiv, hq⟩
    (by decide : Nat.Prime 3) hn3 (by omega)
  have hfive := owner_wheel ⟨hp, hb, hlt, hdiv, hq⟩
    (by decide : Nat.Prime 5) hn5 (by omega)
  simp only [Nat.dvd_iff_mod_eq_zero] at hodd hthree hfive
  exact ⟨hodd, hthree.1, hthree.2, hfive.1, hfive.2⟩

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
        simp only [Finset.mem_product, Finset.mem_range,
          Finset.mem_filter]
        refine ⟨by omega, ⟨Nat.mod_lt _ (by norm_num), ?_⟩⟩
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
  have hmax : p ≤ 5 := by omega
  interval_cases p <;> norm_num at hp hpd ⊢

private theorem quarter_51360_47 : Quarter 51360 47 := by
  intro p hp hpd
  by_contra hbad
  have hmax : p ≤ 11 := by omega
  interval_cases p <;> norm_num at hp hpd ⊢

private theorem quarter_51360_59 : Quarter 51360 59 := by
  intro p hp hpd
  by_contra hbad
  have hmax : p ≤ 14 := by omega
  interval_cases p <;> norm_num at hp hpd ⊢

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

/-- These are actual anchored greedy rejections, not merely abstract
number-theoretic collisions.  The universally selected owner is 1. -/
theorem greedy_three_hits_sharp {B : ℕ → Prop}
    (hG : Greedy true 51360 B) :
    B 1 ∧ ¬ B 23 ∧ ¬ B 47 ∧ ¬ B 59 := by
  have hb : B 1 := by
    apply (hG 1).2
    refine ⟨by norm_num, by norm_num, ?_⟩
    intro b hb hact
    have he : b = 0 := by omega
    subst b
    decide
  refine ⟨hb, ?_, ?_, ?_⟩
  · intro ha
    have hcop := ((hG 23).1 ha).2.2 1 (by omega) (Or.inl hb)
    have hn : ¬ Nat.Coprime (51360-23) (51360-1) := by decide
    exact hn hcop
  · intro ha
    have hcop := ((hG 47).1 ha).2.2 1 (by omega) (Or.inl hb)
    have hn : ¬ Nat.Coprime (51360-47) (51360-1) := by decide
    exact hn hcop
  · intro ha
    have hcop := ((hG 59).1 ha).2.2 1 (by omega) (Or.inl hb)
    have hn : ¬ Nat.Coprime (51360-59) (51360-1) := by decide
    exact hn hcop

/-- A genuinely selected anchored owner cannot be divisible by any
prime divisor of n: offset zero already owns that prime. -/
theorem selected_owner_avoids_prime {n b : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (hb : B b)
    {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) : ¬ q ∣ b := by
  have hstate := (hG b).mp hb
  have hcop : Nat.Coprime (n-b) n := by
    simpa [Active] using hstate.2.2 0 (by omega) (Or.inr ⟨rfl, rfl⟩)
  intro hqb
  have hqnb : q ∣ n-b := Nat.dvd_sub hqn hqb
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqnb, hqn⟩) hcop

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
