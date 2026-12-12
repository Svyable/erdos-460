import PrimorialPrefix

/-!
# One omitted prime kills the restricted shell flip
The exact anchored scan, not a relaxed owner graph, can have a fixed
first omitted prime and an arbitrarily long bounded-mass prefix.
-/

set_option warningAsError true
namespace Erdos460.OneHoleWheel
open Erdos460.Acquisition

/-- Every prime up to D except q divides n; q does not divide n. -/
def Wheel (n D q : Nat) : Prop :=
  Prime q ∧ ¬ q ∣ n ∧ ∀ p, Prime p → p ≤ D → p ≠ q → p ∣ n

def Pure (q a : Nat) : Prop :=
  ∀ p, Prime p → p ∣ a → p = q

theorem coprime_of_distinct_primes {p q : Nat}
    (hp : Prime p) (hq : Prime q) (hne : p ≠ q) :
    Nat.Coprime p q := by
  apply (coprime_iff_no_common_prime (by have := hp.1; omega : 0 < p)).mpr
  intro r hr hrp hrq
  rcases hp.2 r hrp with h | h
  · have := hr.1
    omega
  · subst r
    rcases hq.2 p hrq with h | h
    · have := hp.1
      omega
    · exact hne h

theorem pure_power {q a : Nat} (hq : Prime q) (ha : 0 < a) :
    Pure q a ↔ ∃ k, a = q^k := by
  constructor
  · induction a using Nat.strongRecOn with
    | ind a ih =>
      intro h
      by_cases he : a = 1
      · exact ⟨0, by simp [he]⟩
      · obtain ⟨p,hp,hpd⟩ := prime_factor (by omega : 1 < a)
        have hpq := h p hp hpd
        subst p
        obtain ⟨b,hb⟩ := hpd
        have hbpos : 0 < b := by
          by_cases hz : b = 0
          · simp [hz] at hb
            omega
          · omega
        have hbsmall : b < a := by
          have hmul := Nat.mul_lt_mul_of_pos_right hq.1 hbpos
          simp only [Nat.one_mul] at hmul
          omega
        obtain ⟨k,hk⟩ := (ih b hbsmall hbpos) (fun p hp hd =>
          h p hp (by rw [hb]; exact Nat.dvd_trans hd (Nat.dvd_mul_left b q)))
        refine ⟨k+1,?_⟩
        rw [hb,hk,Nat.pow_succ,Nat.mul_comm]
  · rintro ⟨k,rfl⟩ p hp hd
    by_cases he : p = q
    · exact he
    · have hc := (coprime_of_distinct_primes hp hq he).pow_right k
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 (Nat.dvd_refl p) hd hc)

/-- Exact selection: even possible conflicts with earlier unselected offsets
are excluded for q-powers, except for the harmless unit case. -/
theorem selected_iff_pure {n D q a : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hw : Wheel n D q)
    (hD : D < n) (ha : 0 < a) (had : a ≤ D) :
    S a ↔ Pure q a := by
  obtain ⟨hq,hnq,hw⟩ := hw
  constructor
  · intro hs p hp hpa
    by_cases he : p = q
    · exact he
    · have hpn := hw p hp (Nat.le_trans (Nat.le_of_dvd ha hpa) had) he
      have hpd := Nat.dvd_sub hpn hpa
      have hc := ((hg a).mp hs).2 0 ha (greedy_zero hg (by omega))
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpn (by simpa using hc))
  · intro hs
    apply (hg a).mpr
    refine ⟨by omega,?_⟩
    intro b hba _
    apply (coprime_iff_no_common_prime (by omega : 0 < n-a)).mpr
    intro p hp hpd hpb
    have hgap : p ∣ a-b := by
      have hd := Nat.dvd_sub hpb hpd
      rwa [show n-b-(n-a)=a-b by omega] at hd
    have hple := Nat.le_of_dvd (by omega : 0 < a-b) hgap
    by_cases he : p = q
    · subst p
      have hqle := hq.1
      obtain ⟨r,hr,hrd⟩ := prime_factor (by omega : 1 < a)
      have hrq := hs r hr hrd
      subst r
      apply hnq
      have hd := Nat.dvd_add hpd hrd
      rwa [show n-a+a=n by omega] at hd
    · have hpn := hw p hp (by omega) he
      have hpa : p ∣ a := by
        have hd := Nat.dvd_sub hpn hpd
        rwa [show n-(n-a)=a by omega] at hd
      exact he (hs p hp hpa)

theorem actual_selected_iff_power {n D q a : Nat}
    (hw : Wheel n D q) (hD : D < n) (ha : 0 < a) (had : a ≤ D) :
    selected n a ↔ ∃ k, a = q^k :=
  (selected_iff_pure (selected_greedy n) hw hD ha had).trans (pure_power hw.1 ha)

/-- Product of positive integers up to D not divisible by q. -/
def skipProduct (q D : Nat) : Nat :=
  ((List.range (D+1)).filter (fun a => a % q != 0)).prod

theorem list_prod_pos (xs : List Nat) (h : ∀ x ∈ xs, 0 < x) :
    0 < xs.prod := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem list_dvd_prod {xs : List Nat} {p : Nat} (h : p ∈ xs) :
    p ∣ xs.prod := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl | hh
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hh) (Nat.dvd_mul_left _ _)

theorem list_coprime_prod {q : Nat} (xs : List Nat)
    (h : ∀ x ∈ xs, Nat.Coprime q x) : Nat.Coprime q xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.prod_cons]
    exact (h a (by simp)).mul_right (ih (fun x hx => h x (by simp [hx])))

theorem skipProduct_pos (q D : Nat) : 0 < skipProduct q D := by
  unfold skipProduct
  apply list_prod_pos
  intro a ha
  have h := (List.mem_filter.mp ha).2
  by_cases he : a = 0
  · simp [he] at h
  · omega

theorem prime_coprime_if_nondvd {q x : Nat} (hq : Prime q)
    (hx : ¬ q ∣ x) : Nat.Coprime q x := by
  apply (coprime_iff_no_common_prime (by have := hq.1; omega : 0 < q)).mpr
  intro p hp hpd hpx
  rcases hq.2 p hpd with h | h
  · have := hp.1
    omega
  · subst p
    exact hx hpx

theorem skipProduct_coprime {q : Nat} (hq : Prime q) (D : Nat) :
    Nat.Coprime q (skipProduct q D) := by
  unfold skipProduct
  apply list_coprime_prod
  intro x hx
  apply prime_coprime_if_nondvd hq
  intro hd
  have hm := Nat.mod_eq_zero_of_dvd hd
  have hh := (List.mem_filter.mp hx).2
  simp [hm] at hh

theorem prime_dvd_skipProduct {q p D : Nat} (hq : Prime q) (hp : Prime p)
    (hneq : p ≠ q) (hpD : p ≤ D) : p ∣ skipProduct q D := by
  have hn : ¬ q ∣ p := by
    intro hd
    rcases hp.2 q hd with h | h
    · have := hq.1
      omega
    · exact hneq h.symm
  unfold skipProduct
  apply list_dvd_prod
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩
  have hm : p % q ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  simp [hm]

/-- Construct actual endpoints above every desired height and cutoff,
while keeping the omitted prime genuinely absent from the anchor. -/
theorem cofinal_wheel {q : Nat} (hq : Prime q) (D M : Nat) :
    ∃ n, M < n ∧ D < n ∧ Wheel n D q := by
  let F := skipProduct q D
  let t := q*(D+M+1)+1
  let n := F*t
  have hf : 0 < F := skipProduct_pos q D
  have ht : D+M+1 ≤ t := by
    have hh : D+M+1 ≤ q*(D+M+1) :=
      Nat.le_mul_of_pos_left _ (by have := hq.1; omega)
    omega
  have hn : t ≤ n := Nat.le_mul_of_pos_left t hf
  have htq : ¬ q ∣ t := by
    intro hd
    have hh := Nat.dvd_sub hd (Nat.dvd_mul_right q (D+M+1))
    have he : t-q*(D+M+1)=1 := by omega
    rw [he,Nat.dvd_one] at hh
    have := hq.1
    omega
  have hc := (skipProduct_coprime hq D).mul_right (prime_coprime_if_nondvd hq htq)
  refine ⟨n,by omega,by omega,hq,?_,?_⟩
  · intro hd
    exact Nat.not_coprime_of_dvd_of_dvd hq.1 (Nat.dvd_refl q) hd hc
  · intro p hp hpD hneq
    exact Nat.dvd_trans (prime_dvd_skipProduct hq hp hneq hpD) (Nat.dvd_mul_right F t)

/-- Any two different positive powers of q≥3 have a multiplicative gap
of at least three. -/
theorem powers_spaced {q a b : Nat} (hq : 3 ≤ q)
    (ha : ∃ k, a = q^k) (hb : ∃ k, b = q^k) (hab : a < b) :
    3*a ≤ b := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  have hij : i < j := by
    by_cases he : i < j
    · exact he
    · have hle := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : j ≤ i)
      omega
  calc
    3*q^i ≤ q*q^i := Nat.mul_le_mul_right _ hq
    _ = q^(i+1) := by rw [Nat.pow_succ,Nat.mul_comm]
    _ ≤ q^j := Nat.pow_le_pow_right (by omega) (by omega)

noncomputable def prefixRows (n D : Nat) : List Nat :=
  open Classical in
  (List.range (D+1)).filter fun a => decide (0 < a ∧ selected n a)

/-- Every positive prefix row is known, and the entire prefix is
geometrically spaced. The argument never discards unknown owners. -/
theorem prefix_spaced {n D q : Nat} (hw : Wheel n D q)
    (hn : D < n) (hq : 3 ≤ q) :
    (prefixRows n D).Pairwise (fun a b => 3*a ≤ b) := by
  classical
  unfold prefixRows
  rw [List.pairwise_filter]
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  intro a b ha hb hab has hbs
  obtain ⟨ha0,haS⟩ := of_decide_eq_true has
  obtain ⟨hb0,hbS⟩ := of_decide_eq_true hbs
  exact powers_spaced hq
    ((actual_selected_iff_power hw hn ha0 (by have := List.mem_range.mp ha; omega)).mp haS)
    ((actual_selected_iff_power hw hn hb0 (by have := List.mem_range.mp hb; omega)).mp hbS) hab

def scaledMass (K : Nat) (xs : List Nat) : Nat := (xs.map (fun a => K/a)).sum

/-- Finite geometric estimate with *any* integer scale K, even with
rounded reciprocal weights. Multiplying by a common denominator gives
the exact rational mass estimate. -/
theorem spaced_mass (K a : Nat) (xs : List Nat) (ha : 0 < a)
    (h : (a::xs).Pairwise (fun x y => 3*x ≤ y)) :
    2*scaledMass K (a::xs) ≤ 3*(K/a) := by
  induction xs generalizing a with
  | nil =>
    simp [scaledMass]
    omega
  | cons b bs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp h
    have hab := hh b (by simp)
    have hb : 0 < b := by omega
    have htail := ih b hb ht
    have hdiv : K/b ≤ K/a/3 := by
      rw [Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_left (by omega : a*3 ≤ b) (by omega : 0 < a*3)
    have hrem := Nat.div_mul_le_self (K/a) 3
    change 2*(K/a+scaledMass K (b::bs)) ≤ 3*(K/a)
    omega

theorem prefix_mass_bound {n D q : Nat} (K : Nat)
    (hw : Wheel n D q) (hn : D < n) (hq : 3 ≤ q) :
    2*scaledMass K (prefixRows n D) ≤ 3*K := by
  classical
  have hs := prefix_spaced hw hn hq
  cases he : prefixRows n D with
  | nil => simp [scaledMass]
  | cons a xs =>
    rw [he] at hs
    have hm : a ∈ prefixRows n D := by rw [he]; simp
    have ha : 0 < a := (of_decide_eq_true (List.mem_filter.mp hm).2).1
    have hh := spaced_mass K a xs ha hs
    have hle : K/a ≤ K := Nat.div_le_self _ _
    omega

theorem prime_three : Prime 3 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0 < 3) hd
  have h0 : d ≠ 0 := by intro he; subst d; simp at hd
  have hc : d=1 ∨ d=2 ∨ d=3 := by omega
  rcases hc with h | h | h
  · exact Or.inl h
  · subst d
    exact False.elim ((by decide : ¬ 2 ∣ 3) hd)
  · exact Or.inr h

/-- The key obstruction: z(n)=2 remains fixed, whereas the entire
anchored prefix can have bounded reciprocal mass at any cutoff. -/
theorem cofinal_three_hole (D M : Nat) :
    ∃ n, M < n ∧ D < n ∧ Wheel n D 3 ∧
      (∀ a, 0 < a → a ≤ D → (selected n a ↔ ∃ k, a=3^k)) ∧
      ∀ K, 2*scaledMass K (prefixRows n D) ≤ 3*K := by
  obtain ⟨n,hm,hd,hw⟩ := cofinal_wheel prime_three D M
  exact ⟨n,hm,hd,hw,fun a ha had => actual_selected_iff_power hw hd ha had,
    fun K => prefix_mass_bound K hw hd (by decide)⟩

#print axioms pure_power
#print axioms selected_iff_pure
#print axioms actual_selected_iff_power
#print axioms skipProduct_pos
#print axioms skipProduct_coprime
#print axioms prime_dvd_skipProduct
#print axioms cofinal_wheel
#print axioms powers_spaced
#print axioms prefix_spaced
#print axioms spaced_mass
#print axioms prefix_mass_bound
#print axioms prime_three
#print axioms cofinal_three_hole
end Erdos460.OneHoleWheel
