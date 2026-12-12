import Init

namespace Erdos460.OwnerWall

/-- The strict anchored scan; no assertions at offsets outside (0,n). -/
def Greedy (n : Nat) (B : Nat → Prop) : Prop :=
  ∀ a, 0 < a → a < n →
    (B a ↔ Nat.Coprime (n-a) n ∧
      ∀ b, 0 < b → b < a → B b → Nat.Coprime (n-a) (n-b))

theorem common_one {d x y : Nat} (h : Nat.Coprime x y)
    (hx : d ∣ x) (hy : d ∣ y) : d = 1 := by
  have hdiv := Nat.dvd_gcd hx hy
  rw [h.gcd_eq_one] at hdiv
  exact Nat.dvd_one.mp hdiv

theorem offset_coprime {n a : Nat} (ha : a ≤ n) :
    Nat.Coprime (n-a) n ↔ Nat.Coprime a n := by
  constructor
  · intro h
    show Nat.gcd a n = 1
    apply common_one h
    · have hd := Nat.dvd_sub (Nat.gcd_dvd_right a n) (Nat.gcd_dvd_left a n)
      exact hd
    · exact Nat.gcd_dvd_right a n
  · intro h
    show Nat.gcd (n-a) n = 1
    apply common_one h
    · have hd := Nat.dvd_sub (Nat.gcd_dvd_right (n-a) n)
        (Nat.gcd_dvd_left (n-a) n)
      rwa [show n-(n-a)=a by omega] at hd
    · exact Nat.gcd_dvd_right (n-a) n

theorem odd_of_anchor {n a : Nat} (he : 2 ∣ n) (h : Nat.Coprime a n) :
    a % 2 = 1 := by
  by_cases hne : a % 2 = 1
  · exact hne
  have hdiv : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
  have := common_one h hdiv he
  omega

theorem odd_coprime_two {a : Nat} (h : a % 2 = 1) : Nat.Coprime a 2 := by
  apply Nat.Coprime.symm
  show Nat.gcd 2 a = 1
  rw [Nat.gcd_rec, h]
  decide

/-- No conflict between two anchor-eligible nonunit offsets through 3q.
q is the first integer >1 coprime to the anchor (the least omitted prime). -/
theorem no_internal_conflict {n q a b : Nat}
    (he : 2 ∣ n)
    (hsmall : ∀ r, 1 < r → r < q → ¬ Nat.Coprime r n)
    (hb : 1 < b) (hba : b < a) (han : a < n) (haq : a ≤ 3*q)
    (hca : Nat.Coprime (n-a) n) (hcb : Nat.Coprime (n-b) n) :
    Nat.Coprime (n-a) (n-b) := by
  let r := Nat.gcd (n-a) (n-b)
  have hra : r ∣ n-a := Nat.gcd_dvd_left _ _
  have hrb : r ∣ n-b := Nat.gcd_dvd_right _ _
  have hrc : Nat.Coprime r n := hca.coprime_dvd_left hra
  have hbr : Nat.Coprime b n := (offset_coprime (by omega)).mp hcb
  have har : Nat.Coprime a n := (offset_coprime (by omega)).mp hca
  have hbo := odd_of_anchor he hbr
  have hao := odd_of_anchor he har
  have hqle : q ≤ b := by
    by_cases h : q ≤ b
    · exact h
    · exact False.elim (hsmall b hb (by omega) hbr)
  show r = 1
  by_cases hne : r = 1
  · exact hne
  exfalso
  have hrpos : 0 < r := Nat.gcd_pos_of_pos_left _ (by omega)
  have hrq : q ≤ r := by
    by_cases h : q ≤ r
    · exact h
    · exact False.elim (hsmall r (by omega) (by omega) hrc)
  have hrdiv : r ∣ a-b := by
    have hd := Nat.dvd_sub hrb hra
    rwa [show n-b-(n-a)=a-b by omega] at hd
  have hhalf : r ∣ (a-b)/2 := (hrc.coprime_dvd_right he).dvd_of_dvd_mul_left
    (by rwa [show 2*((a-b)/2)=a-b by omega])
  have hle := Nat.le_of_dvd (by omega : 0 < (a-b)/2) hhalf
  have hre : r = b := by omega
  have hrd : r ∣ b := hre ▸ Nat.dvd_refl r
  have hdn := Nat.dvd_add hrb hrd
  rw [show n-b+b=n by omega] at hdn
  exact hne (common_one hrc (Nat.dvd_refl r) hdn)

theorem one_accepted {n : Nat} {B : Nat → Prop} (hg : Greedy n B)
    (hn : 1 < n) : B 1 := by
  apply (hg 1 (by omega) hn).mpr
  refine ⟨(offset_coprime (by omega)).mpr (by simp [Nat.Coprime]), ?_⟩
  intro b hb hlt _
  omega

/-- Exact acceptance rule in the second window, including 2q+1. -/
theorem second_window {n q a : Nat} {B : Nat → Prop} (hg : Greedy n B)
    (he : 2 ∣ n)
    (hsmall : ∀ r, 1 < r → r < q → ¬ Nat.Coprime r n)
    (ha : 1 < a) (han : a < n) (haq : a ≤ 3*q) :
    B a ↔ Nat.Coprime (n-a) n ∧ Nat.Coprime (n-a) (n-1) := by
  constructor
  · intro h
    have hh := (hg a (by omega) han).mp h
    exact ⟨hh.1, hh.2 1 (by omega) ha (one_accepted hg (by omega))⟩
  · intro h
    apply (hg a (by omega) han).mpr
    refine ⟨h.1, ?_⟩
    intro b hb hba hB
    by_cases h1 : b = 1
    · subst b
      exact h.2
    · exact no_internal_conflict he hsmall (by omega) hba han haq h.1
        ((hg b hb (by omega)).mp hB).1

/-- The sole possible blocker in the second window is the half-gap
itself. The prime interpretation follows when q is the least omitted prime. -/
theorem owner_one_block_iff {n q a : Nat}
    (he : 2 ∣ n)
    (hsmall : ∀ r, 1 < r → r < q → ¬ Nat.Coprime r n)
    (hq : 3 ≤ q) (ha : 1 < a) (han : a < n) (haq : a ≤ 3*q)
    (hca : Nat.Coprime (n-a) n) :
    ¬ Nat.Coprime (n-a) (n-1) ↔ q ≤ (a-1)/2 ∧ (a-1)/2 ∣ n-1 := by
  have hao := odd_of_anchor he ((offset_coprime (by omega)).mp hca)
  constructor
  · intro hn
    let r := Nat.gcd (n-a) (n-1)
    have hra : r ∣ n-a := Nat.gcd_dvd_left _ _
    have hrb : r ∣ n-1 := Nat.gcd_dvd_right _ _
    have hrc : Nat.Coprime r n := hca.coprime_dvd_left hra
    have hrpos : 0 < r := Nat.gcd_pos_of_pos_left _ (by omega)
    have hrne : r ≠ 1 := hn
    have hrq : q ≤ r := by
      by_cases h : q ≤ r
      · exact h
      · exact False.elim (hsmall r (by omega) (by omega) hrc)
    have hdiv : r ∣ a-1 := by
      have hd := Nat.dvd_sub hrb hra
      rwa [show n-1-(n-a)=a-1 by omega] at hd
    have hhalf : r ∣ (a-1)/2 := (hrc.coprime_dvd_right he).dvd_of_dvd_mul_left
      (by rwa [show 2*((a-1)/2)=a-1 by omega])
    obtain ⟨j,hj⟩ := hhalf
    have hj1 : j = 1 := by
      by_cases hj0 : j = 0
      · subst j
        simp at hj
        omega
      by_cases hj1 : j = 1
      · exact hj1
      have hle := Nat.mul_le_mul_left r (show 2 ≤ j by omega)
      omega
    subst j
    simp at hj
    exact ⟨by omega, hj ▸ hrb⟩
  · rintro ⟨hqr,hr⟩ hc
    let r := (a-1)/2
    have hd : r ∣ a-1 := by
      have hh : r ∣ 2*r := Nat.dvd_mul_left r 2
      rwa [show 2*r=a-1 by dsimp [r]; omega] at hh
    have hm := Nat.dvd_sub hr hd
    rw [show n-1-(a-1)=n-a by omega] at hm
    have hone := common_one hc hm hr
    omega

/-- At 3q+2 the previous conclusion is false: n=14, q=3,
offsets 5 and 11 share 3 despite passing the anchor and owner 1. -/
theorem sharp_window_control :
    Nat.Coprime (14-5) 14 ∧ Nat.Coprime (14-11) 14 ∧
    Nat.Coprime (14-5) (14-1) ∧ Nat.Coprime (14-11) (14-1) ∧
    ¬ Nat.Coprime (14-5) (14-11) := by decide

theorem power16_mod5 (k : Nat) : 16^k % 5 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

def start (k : Nat) : Nat := 8*16^k

theorem start_mod5 (k : Nat) : start k % 5 = 3 := by
  unfold start
  rw [Nat.mul_mod, power16_mod5]

theorem start_ge8 (k : Nat) : 8 ≤ start k := by
  have hp : 0 < 16^k := Nat.pow_pos (by decide)
  exact Nat.mul_le_mul_left 8 (show 1 ≤ 16^k by omega)

theorem start_even (k : Nat) : 2 ∣ start k := by
  unfold start
  exact Nat.dvd_trans (by decide : 2 ∣ 8) (Nat.dvd_mul_right 8 (16^k))

theorem odd_coprime_start {a : Nat} (k : Nat) (h : a % 2 = 1) :
    Nat.Coprime a (start k) := by
  have hc := odd_coprime_two h
  exact (hc.pow_right 3).mul_right ((hc.pow_right 4).pow_right k)

/-- A single positive owner (offset 3) blocks every 3+10t below n.
All such offsets pass the anchor test. -/
theorem owner_three_blocks (k t : Nat) {B : Nat → Prop}
    (hg : Greedy (start k) B) (ht : 0 < t) (ha : 3+10*t < start k) :
    B 3 ∧ Nat.Coprime (start k-(3+10*t)) (start k) ∧
      5 ∣ start k-3 ∧ 5 ∣ start k-(3+10*t) ∧ ¬ B (3+10*t) := by
  have hn := start_ge8 k
  have he := start_even k
  have hmod := Nat.mod_eq_zero_of_dvd he
  have h3a : Nat.Coprime (start k-3) (start k) :=
    (offset_coprime (by omega)).mpr (odd_coprime_start k (by decide : 3 % 2 = 1))
  have h31 : Nat.Coprime (start k-3) (start k-1) := by
    have hc : Nat.Coprime 2 (start k-1) :=
      (odd_coprime_two (a := start k-1) (by omega)).symm
    have hh := (offset_coprime (n := start k-1) (a := 2) (by omega)).mpr hc
    rwa [show start k-1-2=start k-3 by omega] at hh
  have hB3 : B 3 := (second_window (q := 3) hg he
    (fun r hr hlt hc => by
      have hre : r = 2 := by omega
      subst r
      have := common_one hc (Nat.dvd_refl 2) he
      omega) (by decide) (by omega) (by decide)).mpr ⟨h3a,h31⟩
  have hcop := (offset_coprime (n := start k) (a := 3+10*t) (by omega)).mpr
    (odd_coprime_start k (a := 3+10*t) (by omega))
  have hm := start_mod5 k
  have h5 : 5 ∣ start k-3 := Nat.dvd_of_mod_eq_zero (by omega)
  have h5a : 5 ∣ start k-(3+10*t) := Nat.dvd_of_mod_eq_zero (by omega)
  refine ⟨hB3,hcop,h5,h5a,?_⟩
  intro hB
  have hc := ((hg _ (by omega) ha).mp hB).2 3 (by decide) (by omega) hB3
  have := common_one hc h5a h5
  omega

theorem pow16_ge_succ (k : Nat) : k+1 ≤ 16^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- Arbitrarily many rejected anchor-eligible offsets with the same
positive owner lie in the strict middle 2<a<sqrt(n). -/
theorem many_middle_blocks (T : Nat) :
    ∃ k, ∀ (B : Nat → Prop), Greedy (start k) B →
      ∀ t, 0<t → t≤T →
        (3+10*t)^2 < start k ∧
        B 3 ∧ Nat.Coprime (start k-(3+10*t)) (start k) ∧
        5 ∣ start k-3 ∧ 5 ∣ start k-(3+10*t) ∧ ¬ B (3+10*t) := by
  let k := (3+10*T)^2
  refine ⟨k, ?_⟩
  intro B hg t ht hT
  have hk := pow16_ge_succ k
  have hnk : k < start k := by
    unfold start
    omega
  have hsq : (3+10*t)^2 ≤ k := by
    unfold k
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hle : 3+10*t ≤ (3+10*t)^2 := by
    rw [Nat.pow_two]
    have h := Nat.mul_le_mul_left (3+10*t) (show 1 ≤ 3+10*t by omega)
    simpa using h
  exact ⟨by omega, owner_three_blocks k t hg ht (by omega)⟩

#print axioms common_one
#print axioms offset_coprime
#print axioms odd_of_anchor
#print axioms odd_coprime_two
#print axioms no_internal_conflict
#print axioms one_accepted
#print axioms second_window
#print axioms owner_one_block_iff
#print axioms sharp_window_control
#print axioms power16_mod5
#print axioms start_mod5
#print axioms start_ge8
#print axioms start_even
#print axioms odd_coprime_start
#print axioms owner_three_blocks
#print axioms pow16_ge_succ
#print axioms many_middle_blocks

end Erdos460.OwnerWall
