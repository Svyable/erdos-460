import CausalPeeling
import ShiftTail

/-!
Exact transport from signed-wheel prime tails to the first causal-peeling
minorant. The results concern the strict anchored process. No asymptotic
mass hypothesis is assumed or proved in this core module.

Sources: `CausalPeeling.lean` (PR #119) and `ShiftTail.lean` (PR #123)
in https://github.com/Svyable/erdos-460.
-/

namespace Erdos460.CausalPeeling.SignedWheel

open Erdos460.Acquisition Erdos460.Acquisition.ShiftTail

/-- Before the positive prime translate, the shift center is the sole
possible collision. This includes the anchor when the shift is zero. -/
theorem positive_prime_collision_iff {M Y s p a : Nat}
    (hw : Wheel M Y) (hM : Y < M) (hsp : s < p)
    (hp : Prime p) (hdY : s + p ≤ Y) (ha : a < s + p) :
    ¬Nat.Coprime (M + s - (s + p)) (M + s - a) ↔ a = s := by
  constructor
  · intro hc
    apply Classical.byContradiction
    intro hne
    apply hc
    apply (coprime_iff_no_common_prime (by omega : 0 < M+s-(s+p))).mpr
    intro q hq hqd hqa
    have hg := gap_dvd ha (by omega : s+p < M+s) hqa hqd
    have hqle := Nat.le_of_dvd (by omega : 0 < s+p-a) hg
    rw [show M+s-(s+p) = M-p by omega] at hqd
    have he := prime_of_shift_mark hw hp hq (by omega) (by omega) hqd
    subst q
    obtain ⟨k,hk⟩ := hg
    have hkpos : 0 < k := by
      by_cases hz : k = 0
      · simp [hz] at hk
        omega
      · omega
    have hkone : k = 1 := by
      by_cases ho : k = 1
      · exact ho
      · have hm := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
        omega
    simp [hkone] at hk
    exact hne (by omega)
  · intro he
    subst a
    have hpM := hw p hp (by omega)
    have hpd : p ∣ M+s-(s+p) := by
      rw [show M+s-(s+p) = M-p by omega]
      exact Nat.dvd_sub hpM (Nat.dvd_refl p)
    exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpd (by simpa using hpM)

/-- For a nontrivial positive shift, its center is already excluded by
the anchor. Thus it cannot block a first-round certificate. -/
theorem shift_center_not_candidate {M Y s : Nat}
    (hw : Wheel M Y) (hs : 2 ≤ s) (hsY : s ≤ Y) :
    ¬Candidate (M+s) s := by
  intro hc
  obtain ⟨p,hp,hps⟩ := prime_factor (by omega : 1 < s)
  have hple := Nat.le_of_dvd (by omega : 0 < s) hps
  have hpM := hw p hp (by omega)
  have hpn := Nat.dvd_add hpM hps
  exact Nat.not_coprime_of_dvd_of_dvd hp.1 (by simpa using hpM) hpn hc.2.2

/-- Every nontrivial positive-shift tail prime enters the first lower
round, even though its mark has a prime factor smaller than the offset. -/
theorem positive_prime_first {M Y s p : Nat}
    (hw : Wheel M Y) (hM : Y < M) (hs : 2 ≤ s) (hsp : s < p)
    (hp : Prime p) (hdY : s + p ≤ Y) :
    lower (M+s) 1 (s+p) := by
  have hcollision : ∀ a, a < s+p →
      (¬Nat.Coprime (M+s-(s+p)) (M+s-a) ↔ a = s) :=
    fun _ ha => positive_prime_collision_iff hw hM hsp hp hdY ha
  have hc : Nat.Coprime (M+s-(s+p)) (M+s) := by
    apply Classical.byContradiction
    intro hnc
    have he := (hcollision 0 (by omega)).mp (by simpa using hnc)
    omega
  refine ⟨⟨by omega,by omega,hc⟩,?_⟩
  intro a _ ha hca
  apply Classical.byContradiction
  intro hnc
  have he := (hcollision a ha).mp hnc
  exact shift_center_not_candidate hw hs (by omega) (he ▸ hca)

/-- The hypothesis excluding shifts zero and one is sharp at every
prime translate: both exceptional shifts fail the first-round test. -/
theorem positive_prime_first_iff {M Y s p : Nat}
    (hw : Wheel M Y) (hM : Y < M) (hsp : s < p)
    (hp : Prime p) (hdY : s + p ≤ Y) :
    lower (M+s) 1 (s+p) ↔ 2 ≤ s := by
  constructor
  · intro hL
    have hG := selected_greedy (M+s)
    have hS := ((bracket hG 1).1 _ hL).2
    by_cases hs : 2 ≤ s
    · exact hs
    · have he : s = 0 ∨ s = 1 := by omega
      rcases he with rfl | rfl
      · have hc := (zero_shift_iff hw hM (by have := hp.1; omega)
          (by simpa using hdY) (by simpa using hG)).mp (by simpa using hS)
        have := hp.1
        omega
      · have hc := (unit_shift_iff hw hM (by have := hp.1; omega)
          (by omega) hdY hG).mp hS
        have := hp.1
        omega
  · exact fun hs => positive_prime_first hw hM hs hsp hp hdY

/-- Negative prime translates are rough and therefore first-round. -/
theorem negative_prime_first {M Y s p : Nat}
    (hw : Wheel M Y) (hM : Y < M) (hs : 0 < s) (hsp : s < p)
    (hp : Prime p) (hpY : p ≤ Y) :
    lower (M-s) 1 (p-s) :=
  rough_in_first (by omega) (by omega)
    (negative_prime_rough hw hM hs hsp hp hpY)

/-- The positive wheel tail is resolved exactly at the first lower
round, with no actual greedy-set hypothesis in the statement. -/
theorem positive_tail_first_iff {M Y s d : Nat}
    (hw : Wheel M Y) (hM : Y < M) (hs : 2 ≤ s)
    (hd : 2*s < d) (hdY : d ≤ Y) :
    lower (M+s) 1 d ↔ Prime (d-s) := by
  constructor
  · intro hL
    have hG := selected_greedy (M+s)
    exact (positive_tail_iff hw hM hs hd hdY hG).mp
      (((bracket hG 1).1 _ hL).2)
  · intro hp
    have he : s+(d-s) = d := by omega
    rw [← he]
    exact positive_prime_first hw hM hs (by omega) hp (by omega)

/-- Past the finite negative-shift transient, the first-round lower
set already coincides with the classified prime tail. -/
theorem negative_tail_first_iff {M Y s d : Nat}
    (hw : Wheel M Y) (hM : Y < M) (hs : 0 < s) (hd : 0 < d)
    (ht : s*s < s+d) (htY : s+d ≤ Y) :
    lower (M-s) 1 d ↔ Prime (s+d) := by
  constructor
  · intro hL
    have hG := selected_greedy (M-s)
    exact (negative_tail_iff hw hM hs hd ht htY hG).mp
      (((bracket hG 1).1 _ hL).2)
  · intro hp
    have he : s+d-s = d := by omega
    rw [← he]
    exact negative_prime_first hw hM hs (by omega) hp htY

/-- A prime displacement from the wheel center gives an eligible
offset exactly when that prime is absent from the anchor. The offset
can lie on either side of the center. -/
theorem prime_displacement_candidate {M Y s p d : Nat}
    (hw : Wheel M Y) (hM : Y < M) (hp : Prime p)
    (hd : 0 < d) (hdY : d ≤ Y) (he : d+p = s ∨ s+p = d)
    (hpn : ¬p ∣ M+s) : Candidate (M+s) d := by
  refine ⟨hd,by omega,?_⟩
  apply (coprime_iff_no_common_prime (by omega : 0 < M+s-d)).mpr
  intro q hq hqd hqn
  have hgap := Nat.dvd_sub hqn hqd
  rw [show M+s-(M+s-d) = d by omega] at hgap
  have hqle := Nat.le_of_dvd hd hgap
  have hqM := hw q hq (by omega)
  have hqs := Nat.dvd_sub hqn hqM
  rw [show M+s-M = s by omega] at hqs
  have hqp : q ∣ p := by
    rcases he with he | he
    · have hh := Nat.dvd_sub hqs hgap
      rwa [show s-d = p by omega] at hh
    · have hh := Nat.dvd_sub hgap hqs
      rwa [show d-s = p by omega] at hh
  have hqp := prime_dvd_prime_eq hp hq hqp
  exact hpn (hqp ▸ hqn)

/-- The offset immediately after the wheel center is rough, for
every nonnegative shift, and enters the first lower round. -/
theorem successor_center_first {M Y s : Nat}
    (hw : Wheel M Y) (hM : Y < M) (hdY : s+1 ≤ Y) :
    lower (M+s) 1 (s+1) := by
  apply rough_in_first (by omega) (by omega)
  intro p hp hpd
  by_cases hle : p ≤ s+1
  · have hpM := hw p hp (by omega)
    rw [show M+s-(s+1) = M-1 by omega] at hpd
    have hpone := Nat.dvd_sub hpM hpd
    rw [show M-(M-1) = 1 by omega] at hpone
    have h := Nat.le_of_dvd (by decide : 0 < 1) hpone
    have := hp.1
    omega
  · omega

/-- The entire positive-shift first-round set after its center is
explicit: the center successor, followed by the primes beyond twice
the shift. This identifies the transient as well as the stable tail. -/
theorem positive_after_center_first_iff {M Y s d : Nat}
    (hw : Wheel M Y) (hM : Y < M) (hs : 2 ≤ s)
    (hsd : s < d) (hdY : d ≤ Y) :
    lower (M+s) 1 d ↔ d = s+1 ∨ (Prime (d-s) ∧ s < d-s) := by
  constructor
  · intro hL
    by_cases hone : d = s+1
    · exact Or.inl hone
    · obtain ⟨p,hp,hpt⟩ := prime_factor (by omega : 1 < d-s)
      have hple := Nat.le_of_dvd (by omega : 0 < d-s) hpt
      have hpM := hw p hp (by omega)
      have hpd : p ∣ M+s-d := by
        rw [show M+s-d = M-(d-s) by omega]
        exact Nat.dvd_sub hpM hpt
      have hpn : ¬p ∣ M+s := fun h =>
        Nat.not_coprime_of_dvd_of_dvd hp.1 hpd h hL.1.2.2
      have hps : s < p := by
        by_cases hsp : s < p
        · exact hsp
        · have hne : p ≠ s := by
            intro he
            exact hpn (Nat.dvd_add hpM (by simpa [he] using Nat.dvd_refl p))
          have hplt : p < s := by omega
          have ha : Candidate (M+s) (s-p) :=
            prime_displacement_candidate hw hM hp (by omega) (by omega)
              (Or.inl (by omega)) hpn
          have hpa : p ∣ M+s-(s-p) := by
            rw [show M+s-(s-p) = M+p by omega]
            exact Nat.dvd_add hpM (Nat.dvd_refl p)
          exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpa
            (hL.2 (s-p) (by omega) (by omega) ha))
      have he : p = d-s := by
        by_cases he : p = d-s
        · exact he
        · have hplt : p < d-s := by omega
          have ha : Candidate (M+s) (s+p) :=
            prime_displacement_candidate hw hM hp (by omega) (by omega)
              (Or.inr rfl) hpn
          have hpa : p ∣ M+s-(s+p) := by
            rw [show M+s-(s+p) = M-p by omega]
            exact Nat.dvd_sub hpM (Nat.dvd_refl p)
          exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpa
            (hL.2 (s+p) (by omega) (by omega) ha))
      exact Or.inr ⟨he ▸ hp,by omega⟩
  · rintro (he | ⟨hp,hsp⟩)
    · subst d
      exact successor_center_first hw hM hdY
    · have he : s+(d-s) = d := by omega
      rw [← he]
      exact positive_prime_first hw hM hs hsp hp (by omega)

#print axioms positive_prime_collision_iff
#print axioms shift_center_not_candidate
#print axioms positive_prime_first
#print axioms positive_prime_first_iff
#print axioms negative_prime_first
#print axioms positive_tail_first_iff
#print axioms negative_tail_first_iff
#print axioms prime_displacement_candidate
#print axioms successor_center_first
#print axioms positive_after_center_first_iff

end Erdos460.CausalPeeling.SignedWheel
