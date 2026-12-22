import AcquisitionFixedPoint
set_option warningAsError true
namespace Erdos460.Acquisition.LockedWheel

/-- All small primes belong to the anchor; all remaining primes through
the cutoff belong to the mark at offset one. -/
def Lock (n Y D : Nat) : Prop :=
  ∀ q, Prime q → q ≤ D → (q ≤ Y → q ∣ n) ∧ (Y < q → q ∣ n-1)

def Eligible (Y a : Nat) : Prop :=
  ∀ q, Prime q → q ∣ a → Y < q

def Smooth (Y m : Nat) : Prop :=
  ∀ q, Prime q → q ∣ m → q ≤ Y

theorem one_selected {n : Nat} (hn : 1 < n) : selected n 1 := by
  apply (selected_greedy n 1).mpr
  refine ⟨hn,?_⟩
  intro b hb _
  have hz : b = 0 := by omega
  subst b
  apply (coprime_iff_no_common_prime (by omega : 0 < n-1)).mpr
  intro q hq hq1 hqn
  have hd := Nat.dvd_sub (show q ∣ n from by simpa using hqn) hq1
  rw [show n-(n-1)=1 by omega, Nat.dvd_one] at hd
  have := hq.1
  omega

/-- Exact prefix classification: sufficiency is as important as necessity.
There is no relaxation to a feasible assignment of prime owners. -/
theorem exact_prefix {n Y D a : Nat} (hl : Lock n Y D)
    (hDn : D < n) (ha : 1 < a) (haD : a ≤ D) :
    selected n a ↔ Eligible Y a ∧ Smooth Y (a-1) := by
  constructor
  · intro hs
    refine ⟨?_,?_⟩
    · intro q hq hqa
      have hqD := (Nat.le_of_dvd (by omega : 0 < a) hqa).trans haD
      by_cases h : q ≤ Y
      · have hqn := (hl q hq hqD).1 h
        have hqna := Nat.dvd_sub hqn hqa
        have hc := ((selected_greedy n a).mp hs).2 0 (by omega)
          (greedy_zero (selected_greedy n) (by omega))
        exact False.elim (Nat.not_coprime_of_dvd_of_dvd hq.1 hqna
          (by simpa using hqn : q ∣ n-0) hc)
      · omega
    · intro q hq hqa
      have hqD := (Nat.le_of_dvd (by omega : 0 < a-1) hqa).trans
        (by omega : a-1 ≤ D)
      by_cases h : q ≤ Y
      · exact h
      · have hq1 := (hl q hq hqD).2 (by omega)
        have hqna := Nat.dvd_sub hq1 hqa
        rw [show n-1-(a-1)=n-a by omega] at hqna
        have hc := ((selected_greedy n a).mp hs).2 1 ha
          (one_selected (by omega))
        exact False.elim (Nat.not_coprime_of_dvd_of_dvd hq.1 hqna hq1 hc)
  · rintro ⟨he,hs⟩
    apply (selected_greedy n a).mpr
    refine ⟨by omega,?_⟩
    intro b hb _
    apply (coprime_iff_no_common_prime (by omega : 0 < n-a)).mpr
    intro q hq hqa hqb
    have hgap := Nat.dvd_sub hqb hqa
    rw [show n-b-(n-a)=a-b by omega] at hgap
    have hqD := (Nat.le_of_dvd (by omega : 0 < a-b) hgap).trans
      (by omega : a-b ≤ D)
    by_cases h : q ≤ Y
    · have hqd := Nat.dvd_sub ((hl q hq hqD).1 h) hqa
      rw [show n-(n-a)=a by omega] at hqd
      have := he q hq hqd
      omega
    · have hqd := Nat.dvd_sub ((hl q hq hqD).2 (by omega)) hqa
      rw [show n-1-(n-a)=a-1 by omega] at hqd
      have := hs q hq hqd
      omega

private theorem prime_dvd_double {q p : Nat} (hq : Prime q)
    (hp : Prime p) (h2 : 2 < q) (hd : q ∣ 2*p) : q = p := by
  have hc : Nat.Coprime q 2 := by
    change Nat.gcd q 2 = 1
    rcases hq.2 _ (Nat.gcd_dvd_left q 2) with h | h
    · exact h
    · have hh := Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_right q 2)
      omega
  rcases hp.2 q (hc.dvd_of_dvd_mul_left hd) with h | h
  · have := hq.1
    omega
  · exact h

/-- Every small factor of an eligible target is its designated prime.
The strict quarter threshold is a consequence, not an input. -/
theorem target_small_factor {n Y D p q : Nat} (hl : Lock n Y D)
    (hDn : D < n) (hY : 2 ≤ Y) (hp : Prime p)
    (haD : 1+2*p ≤ D) (he : Eligible Y (1+2*p))
    (hq : Prime q) (hqD : q ≤ D) (hqd : q ∣ n-(1+2*p)) : q = p := by
  by_cases h : q ≤ Y
  · have hd := Nat.dvd_sub ((hl q hq hqD).1 h) hqd
    rw [show n-(n-(1+2*p))=1+2*p by omega] at hd
    have := he q hq hd
    omega
  · have hd := Nat.dvd_sub ((hl q hq hqD).2 (by omega)) hqd
    rw [show n-1-(n-(1+2*p))=2*p by omega] at hd
    exact prime_dvd_double hq hp (by omega) hd

/-- Actual chronological rejection, with the unique earlier owner label
among primes that could block this offset. -/
theorem actual_target {n Y D p : Nat} (hl : Lock n Y D)
    (hDn : D < n) (hY : 2 ≤ Y) (hp : Prime p) (hpY : Y < p)
    (haD : 1+2*p ≤ D) (he : Eligible Y (1+2*p)) :
    selected n 1 ∧ ¬ selected n (1+2*p) ∧
    p ∣ n-(1+2*p) ∧
    (∀ q, Prime q → q ∣ n-(1+2*p) → 1+2*p < 4*q) ∧
    (∀ b q, b < 1+2*p → selected n b → Prime q →
      q ∣ n-b → q ∣ n-(1+2*p) → b=1 ∧ q=p) := by
  have h1 := one_selected (n:=n) (by omega)
  have hp1 := (hl p hp (by omega)).2 hpY
  have hpd := Nat.dvd_sub hp1 (dvd_mul_left p 2)
  rw [show n-1-2*p=n-(1+2*p) by omega] at hpd
  refine ⟨h1,?_,hpd,?_,?_⟩
  · intro h
    exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hp1
      (((selected_greedy n _).mp h).2 1 (by have := hp.1; omega) h1)
  · intro q hq hqd
    by_cases hqD : q ≤ D
    · have h := target_small_factor hl hDn hY hp haD he hq hqD hqd
      have := hp.1
      omega
    · omega
  · intro b q hb hs hq hqb hqd
    have hd := Nat.dvd_sub hqb hqd
    rw [show n-b-(n-(1+2*p))=1+2*p-b by omega] at hd
    have hqD := (Nat.le_of_dvd (by omega : 0 < 1+2*p-b) hd).trans
      (by omega : 1+2*p-b ≤ D)
    have heq := target_small_factor hl hDn hY hp haD he hq hqD hqd
    subst q
    exact ⟨unique_owner (selected_greedy n) hp hs h1 hqb hp1,rfl⟩

/-- Binary tariff comparison: if H is above D², every target with
k<=D and a<=D is strictly near at owner one. -/
theorem near_height {H D k a : Nat}
    (hH : D*D < H) (hk : k ≤ D) (ha : a ≤ D) :
    k*a < H*1 := by
  have hh := Nat.mul_le_mul hk ha
  omega

#print axioms one_selected
#print axioms exact_prefix
#print axioms actual_target
#print axioms near_height
end Erdos460.Acquisition.LockedWheel
