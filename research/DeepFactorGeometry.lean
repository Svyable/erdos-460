import Init

set_option autoImplicit false

namespace Erdos460DeepGeometry

/-- Strict offset convention: the anchor a=0 is not charged, and a=n is excluded. -/
def StrictOffset (n a : Nat) : Prop := 0 < a ∧ a < n

/-- A divisor-based primality predicate, independent of Mathlib's prime API. -/
def PrimeDiv (m : Nat) : Prop :=
  1 < m ∧ ∀ d, 1 < d → d ∣ m → d = m

/-- Exact large-least-factor predicate, including m=1 vacuously.
    For a<n this is equivalent to P⁻(n-a)>F*a with P⁻(1)=∞. -/
def Deep (n F a : Nat) : Prop :=
  ∀ d, 1 < d → d ∣ n-a → F*a < d

/-- A factor occurring in a list divides its product. -/
theorem member_divides_product (ps : List Nat) (d : Nat)
    (hd : d ∈ ps) : d ∣ ps.prod := by
  induction ps with
  | nil => simp at hd
  | cons p ps ih =>
    obtain (rfl | hmem) := List.mem_cons.mp hd
    · simp only [List.prod_cons]
      exact Nat.dvd_mul_right _ _
    · simp only [List.prod_cons]
      obtain ⟨t, ht⟩ := ih hmem
      refine ⟨p*t,?_⟩
      rw [ht]
      ac_rfl

/-- Factor-count geometry: if every factor exceeds b, then the product
    dominates (b+1)^k, counting repeated factors with multiplicity. -/
theorem power_le_product (b : Nat) (ps : List Nat)
    (h : ∀ p, p ∈ ps → b ≤ p) : b ^ ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : b ≤ p := h p (List.mem_cons.mpr (Or.inl rfl))
    have ht : ∀ q, q ∈ ps → b ≤ q := by
      intro q hq
      exact h q (List.mem_cons.mpr (Or.inr hq))
    have hp' := Nat.mul_le_mul hp (ih ht)
    simpa only [List.prod_cons, List.length_cons, Nat.pow_succ,
      Nat.mul_comm b (b ^ ps.length)] using hp'

/-- Every proposed factorization of an actual deep translate lies
    strictly below the height n in its factor-count geometry. -/
theorem deep_factor_capacity {n F a : Nat} (ha : StrictOffset n a)
    (hdeep : Deep n F a) (ps : List Nat)
    (hfac : ∀ p, p ∈ ps → 1 < p) (he : ps.prod = n-a) :
    (F*a+1) ^ ps.length < n := by
  have ht : ∀ p, p ∈ ps → F*a+1 ≤ p := by
    intro p hp
    have hpdiv : p ∣ n-a := he ▸ member_divides_product ps p hp
    exact Nat.succ_le_of_lt (hdeep p (hfac p hp) hpdiv)
  have hprod := power_le_product (F*a+1) ps ht
  rw [he] at hprod
  obtain ⟨ha0,han⟩ := ha
  omega

/-- The exact critical square boundary prohibits composite translates.
    No analytic sieve or greedy hypothesis enters this lemma. -/
theorem deep_no_two_factors {n F a p q : Nat}
    (ha : StrictOffset n a) (hdeep : Deep n F a)
    (hp : 1 < p) (hq : 1 < q) (he : n-a = p*q)
    (hroot : n ≤ (F*a+1)*(F*a+1)) : False := by
  have hpp : p ∣ n-a := by rw [he]; exact Nat.dvd_mul_right p q
  have hqq : q ∣ n-a := by rw [he]; exact Nat.dvd_mul_left q p
  have hpl : F*a+1 ≤ p := Nat.succ_le_of_lt (hdeep p hp hpp)
  have hql : F*a+1 ≤ q := Nat.succ_le_of_lt (hdeep q hq hqq)
  have hmul := Nat.mul_le_mul hpl hql
  obtain ⟨ha0,han⟩ := ha
  omega

/-- Deep translates at or above the square-root boundary are unit or prime.
    This does not assert that all deep translates are prime. -/
theorem deep_prime_or_unit {n F a : Nat}
    (ha : StrictOffset n a) (hdeep : Deep n F a)
    (hroot : n ≤ (F*a+1)*(F*a+1)) :
    n-a = 1 ∨ PrimeDiv (n-a) := by
  obtain ⟨ha0,han⟩ := ha
  have ha' : StrictOffset n a := ⟨ha0,han⟩
  by_cases hunit : n-a = 1
  · exact Or.inl hunit
  · right
    have hm : 1 < n-a := by
      have : 0 < n-a := by omega
      omega
    apply Classical.byContradiction
    intro hnot
    have hproper : ∃ p, 1 < p ∧ p ∣ n-a ∧ p < n-a := by
      apply Classical.byContradiction
      intro hno
      apply hnot
      refine ⟨hm,?_⟩
      intro p hp hpdiv
      by_cases he : p = n-a
      · exact he
      · have hpbound := Nat.le_of_dvd (by omega : 0 < n-a) hpdiv
        exact False.elim (hno ⟨p,hp,hpdiv,by omega⟩)
    obtain ⟨p,hp,hpdiv,hplt⟩ := hproper
    obtain ⟨q,hqeq⟩ := hpdiv
    have hq : 1 < q := by
      apply Classical.byContradiction
      intro hqbad
      have hcase : q = 0 ∨ q = 1 := by omega
      rcases hcase with hz | ho
      · rw [hz] at hqeq; simp at hqeq; omega
      · rw [ho] at hqeq; simp at hqeq; omega
    exact deep_no_two_factors ha' hdeep hp hq hqeq hroot

/-- For every divisor of a deep translate the common integer n has
    least positive residue exactly the offset a, not a random residue. -/
theorem deep_divisor_residue {n F a p : Nat}
    (ha : StrictOffset n a) (hF : 1 ≤ F) (hdeep : Deep n F a)
    (hp : 1 < p) (hd : p ∣ n-a) : n % p = a := by
  obtain ⟨ha0,han⟩ := ha
  have hlt : a < p := by
    have hh := hdeep p hp hd
    have hf := Nat.mul_le_mul_right a hF
    omega
  obtain ⟨t, ht⟩ := hd
  have hn : n = a + p*t := by omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Any two distinct deep offsets have coprime translates, provided F≥1.
    Thus every deep set is globally admissible before a greedy scan. -/
theorem deep_pairwise_coprime {n F a b : Nat}
    (hF : 1 ≤ F) (hab : a < b) (hbn : b < n)
    (hdeep : Deep n F b) : Nat.Coprime (n-a) (n-b) := by
  change (n-a).gcd (n-b) = 1
  by_cases h : (n-a).gcd (n-b) = 1
  · exact h
  · let p := (n-a).gcd (n-b)
    have hpdiva : p ∣ n-a := Nat.gcd_dvd_left _ _
    have hpdivb : p ∣ n-b := Nat.gcd_dvd_right _ _
    have hpos : 0 < p := by
      apply Classical.byContradiction
      intro hh
      have hzero : p = 0 := by omega
      have hd : 0 ∣ n-b := hzero ▸ hpdivb
      simp at hd
      omega
    have hgt : 1 < p := by omega
    have hdeep' := hdeep p hgt hpdivb
    have hgap : (n-a)-(n-b) = b-a := by omega
    have hg : p ∣ b-a := by
      rw [← hgap]
      exact Nat.dvd_sub hpdiva hpdivb
    have hle : p ≤ b-a := Nat.le_of_dvd (by omega) hg
    have hFbound := Nat.mul_le_mul_right b hF
    exact False.elim (by omega)

/-- Deep translates have no collision with any earlier translated mark,
    including the anchor at b=0. This is valid in both greedy conventions,
    without identifying or switching their schedules. -/
theorem deep_admissible_after_any_history {n F a : Nat}
    (ha : StrictOffset n a) (hF : 1 ≤ F) (hdeep : Deep n F a) :
    ∀ b : Nat, b < a → Nat.Coprime (n-b) (n-a) := by
  intro b hb
  exact deep_pairwise_coprime hF hb ha.2 hdeep

/-- A k-factor deep translate cannot exist at or beyond its
    k-th-root threshold. Repeated prime factors are counted. -/
theorem deep_factor_exclusion {n F a : Nat}
    (ha : StrictOffset n a) (hdeep : Deep n F a)
    (ps : List Nat) (hfac : ∀ p, p ∈ ps → 1 < p)
    (he : ps.prod = n-a)
    (hroot : n ≤ (F*a+1)^ps.length) : False := by
  have hc := deep_factor_capacity ha hdeep ps hfac he
  omega

/-- A composite integer greater than one has a genuine two-factor
    decomposition; the complementary factor is also nonunit. -/
theorem factor_nonprime {m : Nat} (hm : 1 < m)
    (hcomp : ¬ PrimeDiv m) :
    ∃ p q, 1 < p ∧ 1 < q ∧ m = p*q := by
  have hproper : ∃ p, 1 < p ∧ p ∣ m ∧ p < m := by
    apply Classical.byContradiction
    intro hno
    apply hcomp
    refine ⟨hm,?_⟩
    intro p hp hpdiv
    by_cases he : p = m
    · exact he
    · have hle := Nat.le_of_dvd (by omega : 0 < m) hpdiv
      exact False.elim (hno ⟨p,hp,hpdiv,by omega⟩)
  obtain ⟨p,hp,hpdiv,hplt⟩ := hproper
  obtain ⟨q,hqeq⟩ := hpdiv
  refine ⟨p,q,hp,?_,hqeq⟩
  apply Classical.byContradiction
  intro hqbad
  have hcase : q = 0 ∨ q = 1 := by omega
  rcases hcase with hz | ho
  · rw [hz] at hqeq
    simp at hqeq
    omega
  · rw [ho] at hqeq
    simp at hqeq
    omega

/-- The entire upper third-root region consists of units, primes or
    semiprimes. Crucially, semiprimes include squares p*p. -/
theorem deep_unit_prime_semiprime {n F a : Nat}
    (ha : StrictOffset n a) (hdeep : Deep n F a)
    (hroot3 : n ≤ (F*a+1)^3) :
    n-a = 1 ∨ PrimeDiv (n-a) ∨
      ∃ p q, PrimeDiv p ∧ PrimeDiv q ∧ n-a = p*q := by
  by_cases hunit : n-a = 1
  · exact Or.inl hunit
  have hm : 1 < n-a := by
    have hn : 0 < n-a := by
      obtain ⟨ha0, han⟩ := ha
      omega
    omega
  by_cases hp : PrimeDiv (n-a)
  · exact Or.inr (Or.inl hp)
  obtain ⟨p,q,hp1,hq1,hmul⟩ := factor_nonprime hm hp
  have hpprime : PrimeDiv p := by
    apply Classical.byContradiction
    intro hnot
    obtain ⟨u,v,hu,hv,he⟩ := factor_nonprime hp1 hnot
    have hfac : ([u,v,q] : List Nat).prod = n-a := by
      simp only [List.prod_cons, List.prod_nil, Nat.mul_one]
      rw [hmul, he]
      ac_rfl
    exact deep_factor_exclusion ha hdeep [u,v,q]
      (by simp [hu,hv,hq1]) hfac (by simpa using hroot3)
  have hqprime : PrimeDiv q := by
    apply Classical.byContradiction
    intro hnot
    obtain ⟨u,v,hu,hv,he⟩ := factor_nonprime hq1 hnot
    have hfac : ([p,u,v] : List Nat).prod = n-a := by
      simp only [List.prod_cons, List.prod_nil, Nat.mul_one]
      rw [hmul, he]
    exact deep_factor_exclusion ha hdeep [p,u,v]
      (by simp [hu,hv,hp1]) hfac (by simpa using hroot3)
  exact Or.inr (Or.inr ⟨p,q,hpprime,hqprime,hmul⟩)

/-- In the semiprime belt at F*a+1 above the cube root of n, a
    deep composite is forced to be a product of *two actual primes*. -/
theorem deep_composite_semiprime {n F a : Nat}
    (ha : StrictOffset n a) (hdeep : Deep n F a)
    (hroot3 : n ≤ (F*a+1)^3)
    (hunit : n-a ≠ 1) (hcomp : ¬ PrimeDiv (n-a)) :
    ∃ p q, PrimeDiv p ∧ PrimeDiv q ∧ n-a = p*q := by
  rcases deep_unit_prime_semiprime ha hdeep hroot3 with hu | hp | hpq
  · exact False.elim (hunit hu)
  · exact False.elim (hcomp hp)
  · exact hpq

/-- The geometry is sharp as a restriction: n=50, a=1, F=2 gives the
    genuinely deep composite translate 49=7*7 below the square threshold. -/
theorem composite_falsifier :
    StrictOffset 50 1 ∧ Deep 50 2 1 ∧
    ¬ PrimeDiv (50-1) ∧
    (2*1+1)*(2*1+1) < 50 := by
  refine ⟨⟨by decide,by decide⟩,?_,?_,by decide⟩
  · intro d hd hdiv
    apply Classical.byContradiction
    intro hbad
    have he : d = 2 := by omega
    subst d
    simp at hdiv
  · intro h
    have he := h.2 7 (by decide) (by decide : 7 ∣ 50-1)
    omega

#print axioms member_divides_product
#print axioms power_le_product
#print axioms deep_factor_capacity
#print axioms deep_no_two_factors
#print axioms deep_prime_or_unit
#print axioms deep_divisor_residue
#print axioms deep_pairwise_coprime
#print axioms deep_admissible_after_any_history
#print axioms deep_factor_exclusion
#print axioms composite_falsifier
#print axioms factor_nonprime
#print axioms deep_unit_prime_semiprime
#print axioms deep_composite_semiprime
end Erdos460DeepGeometry
