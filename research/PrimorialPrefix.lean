import AcquisitionFixedPoint

/-!
# Primorial-prefix dichotomy for Erdős #460

An exact, entirely finite comparison of the anchored (offset zero selected)
and unanchored scans, at the SAME endpoint.

If every prime ≤ D divides n and D < n:
* in the anchored scan every positive offset ≤ D except 1 is rejected;
* in the unanchored scan the selected offsets ≤ D are exactly 1 and
  the prime offsets.

Neither result proves divergence or boundedness of the full anchored sum.
Both results hold for any endpoint satisfying the displayed wheel condition.
-/

set_option warningAsError true

namespace Erdos460.PrimorialPrefix
open Erdos460.Acquisition

/-- A finite wheel condition; no asymptotic claim is hidden here. -/
def PrimeWheel (n D : Nat) : Prop :=
  ∀ p, Prime p → p ≤ D → p ∣ n

/-- In the zero-anchored scan every positive nonunit in the wheel
prefix is rejected *by the anchor itself*. -/
theorem anchored_prefix_iff {n D a : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hW : PrimeWheel n D)
    (hn : D < n) (ha0 : 0 < a) (haD : a ≤ D) :
    S a ↔ a = 1 := by
  constructor
  · intro hsa
    by_cases he : a = 1
    · exact he
    · obtain ⟨p, hp, hpa⟩ := prime_factor (by omega : 1 < a)
      have hple : p ≤ a := Nat.le_of_dvd ha0 hpa
      have hpn : p ∣ n := hW p hp (by omega)
      have hpd : p ∣ n - a := Nat.dvd_sub hpn hpa
      have h0 : S 0 := greedy_zero hG (by omega)
      have hc : Nat.Coprime (n-a) n := by
        simpa using ((hG a).mp hsa).2 0 ha0 h0
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpn hc)
  · intro ha1
    subst a
    apply (hG 1).mpr
    refine ⟨by omega, ?_⟩
    intro b hb _
    have he : b = 0 := by omega
    subst b
    have hcop : Nat.Coprime (n-1) n := by
      apply (coprime_iff_no_common_prime (by omega : 0 < n-1)).mpr
      intro p hp hpd hpn
      have hunit : p ∣ 1 := by
        have hd := Nat.dvd_sub hpn hpd
        rwa [show n-(n-1)=1 by omega] at hd
      have hle := Nat.le_of_dvd (by decide : 0 < 1) hunit
      have := hp.1
      omega
    simpa using hcop

/-- Unanchored finite scan: positive offsets are tested only against
earlier *positive* selected offsets. In particular 1 is forced. -/
def BareGreedy (n : Nat) (S : Nat → Prop) : Prop :=
  ∀ a, S a ↔ 0 < a ∧ a < n ∧
    ∀ b, (hb : b < a) → 0 < b → S b → Nat.Coprime (n-a) (n-b)

/-- Independent well-founded existence of the unanchored greedy scan. -/
def bareSelected (n a : Nat) : Prop :=
  0 < a ∧ a < n ∧
    ∀ b, (hb : b < a) → 0 < b → bareSelected n b →
      Nat.Coprime (n-a) (n-b)
termination_by a

theorem bareSelected_greedy (n : Nat) : BareGreedy n (bareSelected n) := by
  intro a
  rw [bareSelected]

/-- A prime offset in the wheel prefix cannot collide with ANY earlier
positive offset, whether or not the earlier offset was selected. -/
theorem prime_offset_no_collision {n D a b : Nat}
    (hW : PrimeWheel n D) (hp : Prime a)
    (haD : a ≤ D) (han : a < n)
    (hb : 0 < b) (hba : b < a) :
    Nat.Coprime (n-a) (n-b) := by
  apply (coprime_iff_no_common_prime (by omega : 0 < n-a)).mpr
  intro q hq hqd hqb
  have hgap : q ∣ a-b := by
    have hd : q ∣ (n-b)-(n-a) := Nat.dvd_sub hqb hqd
    rwa [show (n-b)-(n-a)=a-b by omega] at hd
  have hqle : q ≤ a-b := Nat.le_of_dvd (by omega) hgap
  have hqn : q ∣ n := hW q hq (by omega)
  have hqa : q ∣ a := by
    have hd := Nat.dvd_sub hqn hqd
    rwa [show n-(n-a)=a by omega] at hd
  rcases hp.2 q hqa with hunit | heq
  · have := hq.1
    omega
  · omega

theorem bare_prime_selected {n D a : Nat} {S : Nat → Prop}
    (hG : BareGreedy n S) (hW : PrimeWheel n D)
    (hp : Prime a) (haD : a ≤ D) (han : a < n) : S a := by
  apply (hG a).mpr
  refine ⟨by have := hp.1; omega, han, ?_⟩
  intro b hba hb _
  exact prime_offset_no_collision hW hp haD han hb hba

/-- Every nonprime offset ≥ 2 has a smaller prime factor that has
already been selected, so it is genuinely rejected in the bare scan. -/
theorem bare_composite_rejected {n D a : Nat} {S : Nat → Prop}
    (hG : BareGreedy n S) (hW : PrimeWheel n D)
    (hn : D < n) (ha2 : 2 ≤ a) (haD : a ≤ D)
    (hnp : ¬ Prime a) : ¬ S a := by
  obtain ⟨p, hp, hpa⟩ := prime_factor (by omega : 1 < a)
  have hple : p ≤ a := Nat.le_of_dvd (by omega : 0 < a) hpa
  have hne : p ≠ a := by
    intro he
    subst p
    exact hnp hp
  have hpsmall : p < a := by omega
  have hpn : p ∣ n := hW p hp (by omega)
  have hpd : p ∣ n-a := Nat.dvd_sub hpn hpa
  have hpq : p ∣ n-p := Nat.dvd_sub hpn (Nat.dvd_refl p)
  have hselected : S p :=
    bare_prime_selected hG hW hp (by omega) (by omega)
  intro hsa
  have hc := ((hG a).mp hsa).2.2 p hpsmall (by have := hp.1; omega) hselected
  exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpq hc

/-- Exact positive-prefix dichotomy. This is a much stronger statement
than a lower bound on the number of selected prime offsets. -/
theorem bare_prefix_iff {n D a : Nat} {S : Nat → Prop}
    (hG : BareGreedy n S) (hW : PrimeWheel n D)
    (hn : D < n) (haD : a ≤ D) :
    S a ↔ a = 1 ∨ Prime a := by
  constructor
  · intro hsa
    have ha0 := ((hG a).mp hsa).1
    by_cases he : a = 1
    · exact Or.inl he
    · right
      by_cases hp : Prime a
      · exact hp
      · exact False.elim (bare_composite_rejected hG hW hn (by omega) haD hp hsa)
  · rintro (rfl | hp)
    · apply (hG 1).mpr
      refine ⟨by omega, by omega, ?_⟩
      intro b hba hb _
      omega
    · exact bare_prime_selected hG hW hp haD (by omega)

/-- The two independent recursive implementations satisfy the same
finite-wheel theorem, without assuming that a putative greedy history exists. -/
theorem actual_anchored_prefix {n D a : Nat}
    (hW : PrimeWheel n D) (hn : D < n)
    (ha0 : 0 < a) (haD : a ≤ D) :
    selected n a ↔ a = 1 :=
  anchored_prefix_iff (selected_greedy n) hW hn ha0 haD

theorem actual_bare_prefix {n D a : Nat}
    (hW : PrimeWheel n D) (hn : D < n) (haD : a ≤ D) :
    bareSelected n a ↔ a = 1 ∨ Prime a :=
  bare_prefix_iff (bareSelected_greedy n) hW hn haD

/-- An elementary core-only factorial product; using no analytic results. -/
def wheelFactorial : Nat → Nat
  | 0 => 1
  | d+1 => (d+1) * wheelFactorial d

theorem wheelFactorial_pos (D : Nat) : 0 < wheelFactorial D := by
  induction D with
  | zero => decide
  | succ d ih =>
    rw [wheelFactorial]
    exact Nat.mul_pos (by omega) ih

theorem dvd_wheelFactorial {p D : Nat} (hp : 0 < p) (hD : p ≤ D) :
    p ∣ wheelFactorial D := by
  induction D with
  | zero => omega
  | succ d ih =>
    by_cases he : p = d+1
    · subst p
      exact Nat.dvd_mul_right (d+1) (wheelFactorial d)
    · have hd : p ≤ d := by omega
      obtain ⟨k, hk⟩ := ih hd
      refine ⟨(d+1)*k, ?_⟩
      simp [wheelFactorial, hk, Nat.mul_assoc, Nat.mul_comm]

theorem wheelFactorial_large (D : Nat) : D < wheelFactorial (D+1) := by
  have hpos := wheelFactorial_pos D
  have hh : D+1 ≤ (D+1)*wheelFactorial D := by
    calc
      D+1 = (D+1)*1 := by omega
      _ ≤ (D+1)*wheelFactorial D :=
        Nat.mul_le_mul_left (D+1) (by omega)
  rw [wheelFactorial]
  omega

/-- For ANY cutoff and height, a genuinely larger endpoint can be built
whose zero-anchored greedy scan has no selected positive offset in [2,D].
This is a cofinal finite obstruction, not a bounded *full* sum. -/
theorem cofinal_anchored_gap (D M : Nat) :
    ∃ n, M < n ∧ D < n ∧
      ∀ a, 0 < a → a ≤ D → (selected n a ↔ a = 1) := by
  let F := wheelFactorial (D+1)
  let n := F*(M+1)
  have hF : 0 < F := wheelFactorial_pos (D+1)
  have hFD : D < F := wheelFactorial_large D
  have hm : M < n := by
    have hh : M+1 ≤ F*(M+1) := by
      calc
        M+1 = 1*(M+1) := by omega
        _ ≤ F*(M+1) := Nat.mul_le_mul_right (M+1) (by omega)
    omega
  have hd : D < n := by
    have hh : F ≤ F*(M+1) := by
      calc
        F = F*1 := by omega
        _ ≤ F*(M+1) := Nat.mul_le_mul_left F (by omega)
    omega
  have hw : PrimeWheel n D := by
    intro p hp hpD
    have hdvd : p ∣ F := dvd_wheelFactorial (by have := hp.1; omega) (by omega)
    exact Nat.dvd_trans hdvd (Nat.dvd_mul_right F (M+1))
  exact ⟨n, hm, hd, fun a ha haD =>
    actual_anchored_prefix hw hd ha haD⟩

/-- Explicit small wheel: 210 is divisible by 2, 3, 5, and 7. -/
theorem wheel_210 : PrimeWheel 210 7 := by
  intro p hp hle
  have hlo : 2 ≤ p := by have := hp.1; omega
  have hcases : p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · rcases hp.2 2 (by decide : 2 ∣ 4) with h | h <;> omega
  · decide
  · rcases hp.2 2 (by decide : 2 ∣ 6) with h | h <;> omega
  · decide

theorem anchored_210 {a : Nat} (ha0 : 0 < a) (ha : a ≤ 7) :
    selected 210 a ↔ a=1 :=
  actual_anchored_prefix wheel_210 (by omega) ha0 ha

theorem bare_210 {a : Nat} (ha : a ≤ 7) :
    bareSelected 210 a ↔ a=1 ∨ Prime a :=
  actual_bare_prefix wheel_210 (by omega) ha

#print axioms anchored_prefix_iff
#print axioms bareSelected_greedy
#print axioms prime_offset_no_collision
#print axioms bare_prime_selected
#print axioms bare_composite_rejected
#print axioms bare_prefix_iff
#print axioms actual_anchored_prefix
#print axioms actual_bare_prefix
#print axioms wheelFactorial_pos
#print axioms dvd_wheelFactorial
#print axioms wheelFactorial_large
#print axioms cofinal_anchored_gap
#print axioms wheel_210
#print axioms anchored_210
#print axioms bare_210

end Erdos460.PrimorialPrefix
