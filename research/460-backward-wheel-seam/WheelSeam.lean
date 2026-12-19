import Lean

namespace RoughWheelSeam

def Avoids (x a : Nat) : Prop :=
  ∀ q : Nat, 2 ≤ q → q ≤ a → ¬ q ∣ x

def Survives (n a : Nat) : Prop :=
  0 < a ∧ a < n ∧ Avoids (n - a) a

def Wheel (P D : Nat) : Prop :=
  ∀ q : Nat, 2 ≤ q → q ≤ D → q ∣ P

/-- Under the wheel, the left reflection tests the cofactor on the other side. -/
theorem left_iff {P D h a : Nat} (hw : Wheel P D) (hP : D < P)
    (ha : 0 < a) (hcut : h + a ≤ D) :
    Survives (P - h) a ↔ Avoids (h + a) a := by
  have hexpr : (P - h) - a = P - (h + a) := by omega
  have hh : a < P - h := by omega
  have hdiv (q : Nat) (hq : 2 ≤ q) (hqa : q ≤ a) :
      q ∣ (P - h) - a ↔ q ∣ h + a := by
    rw [hexpr]
    exact Nat.dvd_sub_iff_right (by omega) (hw q hq (by omega))
  constructor
  · intro hs q hq hqa hbad
    exact hs.2.2 q hq hqa ((hdiv q hq hqa).mpr hbad)
  · intro hs
    refine ⟨ha, hh, ?_⟩
    intro q hq hqa hbad
    exact hs q hq hqa ((hdiv q hq hqa).mp hbad)

/-- The right of the wheel copies the tiny endpoint below the seam, including its exact exceptions. -/
theorem right_iff {P D h a : Nat} (hw : Wheel P D) (hP : D < P)
    (ha : 0 < a) (hcut : a ≤ D) :
    Survives (P + h) a ↔ Survives h a ∨ a = h + 1 ∨ (h = 1 ∧ a = 1) := by
  have hvalid : a < P + h := by omega
  by_cases hlt : a < h
  · have hexpr : P + h - a = P + (h - a) := by omega
    have hdiv (q : Nat) (hq : 2 ≤ q) (hqa : q ≤ a) :
        q ∣ P + h - a ↔ q ∣ h - a := by
      rw [hexpr]
      exact (Nat.dvd_add_iff_right (hw q hq (by omega))).symm
    constructor
    · intro hs
      refine Or.inl ⟨ha, hlt, ?_⟩
      intro q hq hqa hbad
      exact hs.2.2 q hq hqa ((hdiv q hq hqa).mpr hbad)
    · intro hs
      rcases hs with hs | hs | hs
      · refine ⟨ha, hvalid, ?_⟩
        intro q hq hqa hbad
        exact hs.2.2 q hq hqa ((hdiv q hq hqa).mp hbad)
      · omega
      · have hh := hs.1
        have ha' := hs.2
        omega
  · have unit_survives (hu : a = 1) : Survives (P + h) a := by
      refine ⟨ha, hvalid, ?_⟩
      intro q hq hqa
      omega
    have seam_survives (he : a = h + 1) : Survives (P + h) a := by
      refine ⟨ha, hvalid, ?_⟩
      intro q hq hqa hbad
      have hexpr : P - (P + h - a) = 1 := by omega
      have hone := Nat.dvd_sub (hw q hq (by omega)) hbad
      rw [hexpr, Nat.dvd_one] at hone
      omega
    constructor
    · intro hs
      by_cases he : a = h + 1
      · exact Or.inr (Or.inl he)
      by_cases hsame : a = h
      · have hau : a = 1 := by
          by_cases hEq : a = 1
          · exact hEq
          · have htwo : 2 ≤ a := by omega
            have hp : a ∣ P := hw a htwo hcut
            have heq : P + h - a = P := by omega
            have hbad : a ∣ P + h - a := by
              rw [heq]
              exact hp
            exact False.elim (hs.2.2 a htwo (Nat.le_refl a) hbad)
        exact Or.inr (Or.inr ⟨by omega, hau⟩)
      · have htwo : 2 ≤ a - h := by omega
        have hle : a - h ≤ a := by omega
        have hp := hw (a - h) htwo (by omega)
        have hblock := Nat.dvd_sub hp (Nat.dvd_refl (a - h))
        have heq : P - (a - h) = P + h - a := by omega
        rw [heq] at hblock
        exact False.elim (hs.2.2 (a - h) htwo hle hblock)
    · intro hs
      rcases hs with hs | hs | hs
      · exact False.elim (hlt hs.2.1)
      · exact seam_survives hs
      · exact unit_survives hs.2

/-- A full right endpoint interval can be empty on a whole offset band. -/
theorem quiet_block {P D A B h a : Nat} (hw : Wheel P D) (hP : D < P)
    (hh : h + 2 ≤ A) (ha : A ≤ a) (hab : a ≤ B) (hbd : B ≤ D) :
    ¬ Survives (P + h) a := by
  intro hs
  rcases (right_iff hw hP (by omega) (by omega)).mp hs with hv | he | he
  · have hl := hv.2.1
    omega
  · omega
  · have hl := he.2
    omega

/-- One more endpoint makes the first offset of the band survive. -/
theorem first_after_quiet_block {P D A : Nat} (hw : Wheel P D) (hP : D < P)
    (hA : 2 ≤ A) (hAD : A ≤ D) :
    Survives (P + (A - 1)) A :=
  (right_iff hw hP (by omega) hAD).mpr (Or.inr (Or.inl (by omega)))

/-- Omitting the additional offset at h=1 would give a false copy rule. -/
theorem one_exception : Survives 7 1 ∧ ¬ Survives 1 1 ∧ (1 : Nat) ≠ 1 + 1 := by
  refine ⟨⟨by decide, by decide, ?_⟩, ?_, by decide⟩
  · intro q hq hqa
    omega
  · intro hs
    have hl := hs.2.1
    omega

end RoughWheelSeam

#print axioms RoughWheelSeam.left_iff
#print axioms RoughWheelSeam.right_iff
#print axioms RoughWheelSeam.quiet_block
#print axioms RoughWheelSeam.first_after_quiet_block
#print axioms RoughWheelSeam.one_exception
