import Lean

namespace Erdos460.RecursiveEndpoint

/-- Every endpoint in the half-open interval [lo, hi) has property P. -/
def Holds (P : Nat → Prop) (lo hi : Nat) : Prop :=
  ∀ n, lo ≤ n → n < hi → P n

/-- The seam belongs only to the right child. No endpoint can disappear. -/
theorem holds_split (P : Nat → Prop) {lo mid hi : Nat}
    (hl : lo ≤ mid) (hr : mid ≤ hi) :
    Holds P lo hi ↔ Holds P lo mid ∧ Holds P mid hi := by
  constructor
  · intro h
    exact ⟨fun n hn hm => h n hn (by omega),
      fun n hm hn => h n (by omega) hn⟩
  · rintro ⟨left, right⟩ n hn hh
    by_cases hm : n < mid
    · exact left n hn hm
    · exact right n (by omega) hh

/-- The first uncovered endpoint survives arbitrary valid subdivision. -/
theorem gap_split (P : Nat → Prop) {lo mid hi : Nat}
    (hl : lo ≤ mid) (hr : mid ≤ hi) :
    (∃ n, lo ≤ n ∧ n < hi ∧ ¬ P n) ↔
    (∃ n, lo ≤ n ∧ n < mid ∧ ¬ P n) ∨
    (∃ n, mid ≤ n ∧ n < hi ∧ ¬ P n) := by
  constructor
  · rintro ⟨n, h₁, h₂, hp⟩
    by_cases hm : n < mid
    · exact Or.inl ⟨n, h₁, hm, hp⟩
    · exact Or.inr ⟨n, by omega, h₂, hp⟩
  · rintro (⟨n, h₁, h₂, hp⟩ | ⟨n, h₁, h₂, hp⟩)
    · exact ⟨n, h₁, by omega, hp⟩
    · exact ⟨n, by omega, h₂, hp⟩

/-- Recursive certificate: leaves provide a local coverage proof and the
strictly interior seam makes both children smaller. -/
inductive Certificate (Leaf : Nat → Nat → Prop) : Nat → Nat → Prop where
  | leaf {lo hi} : Leaf lo hi → Certificate Leaf lo hi
  | split {lo mid hi} : lo < mid → mid < hi →
      Certificate Leaf lo mid → Certificate Leaf mid hi → Certificate Leaf lo hi

theorem Certificate.sound {Leaf : Nat → Nat → Prop} {P : Nat → Prop}
    (localSound : ∀ lo hi, Leaf lo hi → Holds P lo hi)
    {lo hi : Nat} (cert : Certificate Leaf lo hi) : Holds P lo hi := by
  induction cert with
  | leaf h => exact localSound _ _ h
  | split hl hr _ _ ihl ihr =>
    exact (holds_split P (Nat.le_of_lt hl) (Nat.le_of_lt hr)).2 ⟨ihl, ihr⟩

/-- Adjacent multiples leave an open interval where a shift bridge cannot root. -/
theorem no_dvd_between {d base x : Nat} (hb : d ∣ base)
    (hx : base < x) (hxd : x < base + d) : ¬ d ∣ x := by
  rintro ⟨b, rfl⟩
  obtain ⟨a, rfl⟩ := hb
  have hab : a < b := by
    apply Nat.lt_of_not_ge
    intro h
    exact (Nat.not_le_of_lt hx) (Nat.mul_le_mul_left d h)
  have step := Nat.mul_le_mul_left d (show a + 1 ≤ b by omega)
  rw [Nat.mul_add, Nat.mul_one] at step
  exact (Nat.not_le_of_lt hxd) step

/-- A centre must be divisible by one of the admissible retained moduli
and be within H of the endpoint, on either side. -/
def NearCentre (Allowed : Nat → Prop) (H n : Nat) : Prop :=
  ∃ d, Allowed d ∧ ∃ x, d ∣ x ∧ x ≤ n + H ∧ n ≤ x + H

/-- Both mirror directions fail on the same interior gap. The uniform period
condition can come from a primorial and the retained moduli from omitted primes. -/
theorem no_near_centre_on_gap {Allowed : Nat → Prop} {base D H lo hi : Nat}
    (hPeriod : ∀ d, Allowed d → d ∣ base)
    (hSize : ∀ d, Allowed d → D ≤ d)
    (hLeft : base + H < lo) (hRight : hi + H ≤ base + D) :
    Holds (fun n => ¬ NearCentre Allowed H n) lo hi := by
  rintro n hLo hHi ⟨d, hd, x, hdx, hx₁, hx₂⟩
  have hp := hPeriod d hd
  have hs := hSize d hd
  exact no_dvd_between hp (by omega) (by omega) hdx

/-- With a fixed reservoir of retained moduli, the obstruction recurs
arbitrarily late, not just at the first interval past the period. -/
theorem arbitrarily_late_gap {Allowed : Nat → Prop} {B D H : Nat}
    (hB : 0 < B) (hPeriod : ∀ d, Allowed d → d ∣ B)
    (hSize : ∀ d, Allowed d → D ≤ d) (hGap : 2 * H + 2 ≤ D) :
    ∀ K, ∃ n ≥ K, ¬ NearCentre Allowed H n := by
  intro K
  let base := B * (K + 1)
  have hKb : K + 1 ≤ base := by
    simpa [base] using (Nat.mul_le_mul_right (K + 1) (show 1 ≤ B by omega))
  have hBase : ∀ d, Allowed d → d ∣ base := by
    intro d hd
    obtain ⟨k, hk⟩ := hPeriod d hd
    refine ⟨k * (K + 1), ?_⟩
    rw [show base = B * (K + 1) from rfl, hk, Nat.mul_assoc]
  have hh := no_near_centre_on_gap (H := H) (lo := base + H + 1) (hi := base + H + 2)
    hBase hSize (by omega) (by omega)
  exact ⟨base + H + 1, by omega, hh (base + H + 1) (by omega) (by omega)⟩

/-- Bisect both halves: four local checks still certify the original interval. -/
theorem four_slices (P : Nat → Prop) {lo q₁ mid q₂ hi : Nat}
    (h₁ : lo ≤ q₁) (h₂ : q₁ ≤ mid) (h₃ : mid ≤ q₂) (h₄ : q₂ ≤ hi) :
    Holds P lo hi ↔
      (Holds P lo q₁ ∧ Holds P q₁ mid) ∧
      (Holds P mid q₂ ∧ Holds P q₂ hi) := by
  rw [holds_split P (Nat.le_trans h₁ h₂) (Nat.le_trans h₃ h₄),
      holds_split P h₁ h₂, holds_split P h₃ h₄]

/-- Example with exactly two retained moduli, on both sides and at the seam. -/
theorem two_moduli_gap :
    Holds (fun n => ¬ NearCentre (fun d => d = 10 ∨ d = 15) 2 n) 33 38 := by
  apply no_near_centre_on_gap (base := 30) (D := 10)
  · intro d hd
    rcases hd with rfl | rfl <;> decide
  · intro d hd
    rcases hd with rfl | rfl <;> decide
  · decide
  · decide

/-- The endpoints adjacent to the gap are covered: the strict inequalities
in the no-coverage statement are real boundaries, not proof artifacts. -/
theorem two_moduli_boundary :
    NearCentre (fun d => d = 10 ∨ d = 15) 2 32 ∧
    NearCentre (fun d => d = 10 ∨ d = 15) 2 38 := by
  exact ⟨⟨10, Or.inl rfl, 30, by decide, by decide, by decide⟩,
         ⟨10, Or.inl rfl, 40, by decide, by decide, by decide⟩⟩

end Erdos460.RecursiveEndpoint

#print axioms Erdos460.RecursiveEndpoint.holds_split
#print axioms Erdos460.RecursiveEndpoint.gap_split
#print axioms Erdos460.RecursiveEndpoint.Certificate.sound
#print axioms Erdos460.RecursiveEndpoint.no_dvd_between
#print axioms Erdos460.RecursiveEndpoint.no_near_centre_on_gap
#print axioms Erdos460.RecursiveEndpoint.two_moduli_gap
#print axioms Erdos460.RecursiveEndpoint.arbitrarily_late_gap
#print axioms Erdos460.RecursiveEndpoint.four_slices
#print axioms Erdos460.RecursiveEndpoint.two_moduli_boundary
