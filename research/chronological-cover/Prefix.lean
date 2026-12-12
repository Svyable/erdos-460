import Causal
import Multiple

namespace ChronologicalCover
open PrimeCapacity

/-- Every positive offset below n is an actual candidate of the
strict initial scan. -/
theorem positive_mem_candidates (n b : Nat)
    (hb0 : 0 < b) (hbn : b < n) :
    b ∈ (List.range n |>.drop 1) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.range_succ_eq_map]
    simp only [List.drop_one, List.tail_cons, List.mem_map]
    cases b with
    | zero => omega
    | succ b =>
      exact ⟨b, List.mem_range.mpr (by omega), rfl⟩

/-- Two distinct atomic integers are coprime, from the exact
trial-division atomic definition (without Mathlib primality). -/
theorem atomic_distinct_coprime (p q : Nat)
    (hp : Atomic p) (hq : Atomic q) (hne : p ≠ q) :
    Nat.Coprime p q := by
  apply Classical.byContradiction
  intro hn
  have hpos : 0 < Nat.gcd p q :=
    Nat.gcd_pos_of_pos_left q (by have := hp.1; omega : 0 < p)
  have hg : 2 ≤ Nat.gcd p q := by omega
  have hp' : Nat.gcd p q = p :=
    hp.2 _ hg (Nat.gcd_dvd_left _ _)
  have hq' : Nat.gcd p q = q :=
    hq.2 _ hg (Nat.gcd_dvd_right _ _)
  exact hne (hp'.symm.trans hq')

/-- Every prime up to D is an anchor factor if the actual greedy
scan has no accepted offset among 2..D.
The induction uses chronological predecessor witnesses, rather
than an arbitrary final compatible covering. -/
theorem no_early_forces_atomic_divisor (n D : Nat)
    (hD : D < n)
    (hno : ∀ b ∈ CausalCut.Anchored n,
      2 ≤ b → b ≤ D → False) :
    ∀ p : Nat, Atomic p → p ≤ D → p ∣ n := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro hp hpD
    have hp_lt : p < n := by omega
    have hb : p ∈ (List.range n |>.drop 1) :=
      positive_mem_candidates n p (by have := hp.1; omega : 0 < p) hp_lt
    rcases anchored_earlier_cover n p hb with hsel | ⟨c,hc,hcp,g,hg,hd,he⟩
    · exact False.elim (hno p hsel hp.1 hpD)
    · have hcsmall : c < 2 := by
        by_cases h2 : 2 ≤ c
        · exact False.elim (hno c hc h2 (by omega))
        · omega
      have hc01 : c=0 ∨ c=1 := by omega
      rcases hc01 with hzero | hone
      · subst c
        have hgn : g ∣ n := by simpa using he
        have hgp : g ∣ p := by
          have hdiv := Nat.dvd_sub hgn hd
          have hsub : n - (n-p) = p := by omega
          simpa only [hsub] using hdiv
        have hgeq : g = p := hp.2 g hg hgp
        subst g
        exact hgn
      · subst c
        have hgp : g ∣ p - 1 := by
          have hdiv := Nat.dvd_sub he hd
          have hsub : (n-1)-(n-p) = p-1 := by omega
          simpa only [hsub] using hdiv
        obtain ⟨q,hq,hqg,hqle⟩ := atomic_factor_exists g hg
        have hqpm : q ∣ p - 1 := Nat.dvd_trans hqg hgp
        have hq_lt : q < p := by
          have hle := Nat.le_of_dvd (by omega : 0 < p-1) hqpm
          omega
        have hqn : q ∣ n := ih q hq_lt hq (by omega)
        have hqn1 : q ∣ n-1 := Nat.dvd_trans hqg he
        have hone : q ∣ 1 := by
          have hdiv := Nat.dvd_sub hqn hqn1
          have hsub : n-(n-1) = 1 := by omega
          simpa only [hsub] using hdiv
        have hlt : q ≤ 1 := Nat.le_of_dvd (by decide) hone
        exact False.elim (by have := hq.1; omega)

/-- List of atomic factors in the exact executable primorial is
pairwise coprime, with no imported prime factorization library. -/
theorem primorial_factor_pairwise (D : Nat) :
    ((List.range (D+1)).filter CausalCut.primeTest).Pairwise Nat.Coprime := by
  apply List.pairwise_filter.mpr
  have hne : (List.range (D+1)).Pairwise (· ≠ ·) :=
    List.nodup_iff_pairwise_ne.mp List.nodup_range
  apply List.Pairwise.imp (l := List.range (D+1))
    (fun {p q} hpq hpt hqt =>
      atomic_distinct_coprime p q
        (primeTest_atomic p hpt) (primeTest_atomic q hqt) hpq) hne

/-- The full finite prime product divides n whenever all its
atomic factors divide n; this packages the multiplicative CRT height
constraint for a *single common integer* n. -/
theorem primorial_dvd_of_atomic_divisors (n D : Nat)
    (h : ∀ p : Nat, Atomic p → p ≤ D → p ∣ n) :
    CausalCut.primorial D ∣ n := by
  unfold CausalCut.primorial
  apply factors_product_dvd n _ (primorial_factor_pairwise D)
  intro p hp
  obtain ⟨hpr, htest⟩ := List.mem_filter.mp hp
  have hD : p ≤ D := by
    have ht := List.mem_range.mp hpr
    omega
  exact h p (primeTest_atomic p htest) hD

/-- Exact primorial prefix rigidity, both directions, for the
ACTUAL anchored increasing greedy order. If only 0 and 1 are
selected through D<n, the full primorial P(D) DIVIDES n, and
conversely. This is a height obstruction to low-weight CRT
constructions, not the full Erdős #460 divergence. -/
theorem anchored_prefix_rigidity (n D : Nat) (hD : D < n) :
    (∀ b ∈ CausalCut.Anchored n, b ≤ D → b = 0 ∨ b = 1) ↔
      CausalCut.primorial D ∣ n := by
  constructor
  · intro hprefix
    have hno : ∀ b ∈ CausalCut.Anchored n,
        2 ≤ b → b ≤ D → False := by
      intro b hb h2 hbd
      rcases hprefix b hb hbd with hzero | hone <;> omega
    apply primorial_dvd_of_atomic_divisors n D
    exact no_early_forces_atomic_divisor n D hD hno
  · intro hmultiple
    intro b hb hbd
    exact primorial_multiple_no_early_owners n D b hmultiple hb hbd

/-- A genuine Jacobsthal obstruction: a CRT construction keeping
only owner 1 through D requires n at least the ENTIRE product P(D).
Thus it cannot occur at any 0<n<P(D) with D<n. -/
theorem no_one_owner_below_primorial_height (n D : Nat)
    (hD : D < n) (hpositive : 0 < n)
    (hsmall : n < CausalCut.primorial D) :
    ∃ b ∈ CausalCut.Anchored n,
      2 ≤ b ∧ b ≤ D := by
  apply Classical.byContradiction
  intro hnone
  have hprefix : ∀ b ∈ CausalCut.Anchored n,
      b ≤ D → b = 0 ∨ b = 1 := by
    intro b hb hbd
    by_cases h2 : 2 ≤ b
    · exact False.elim (hnone ⟨b,hb,h2,hbd⟩)
    · omega
  have hprim := (anchored_prefix_rigidity n D hD).mp hprefix
  have hle : CausalCut.primorial D ≤ n :=
    Nat.le_of_dvd hpositive hprim
  omega

/-- The first atomic p which is absent from the anchor is
necessarily acquired right at offset p. This uses the global
chronological predecessor certificate, not a heuristic. -/
theorem first_missing_atomic_selected (n p : Nat)
    (hp : Atomic p) (hpn : p < n) (hnot : ¬ p ∣ n)
    (hsmaller : ∀ q < p, Atomic q → q ∣ n) :
    p ∈ CausalCut.Anchored n := by
  apply Classical.byContradiction
  intro hnotselected
  have hsmall : CausalCut.primorial (p-1) ∣ n := by
    apply primorial_dvd_of_atomic_divisors n (p-1)
    intro q hq hqle
    apply hsmaller q
    · have hpp := hp.1
      omega
    · exact hq
  have hpminus : p-1 < n := by omega
  have hprefix := (anchored_prefix_rigidity n (p-1) hpminus).mpr hsmall
  have hno : ∀ b ∈ CausalCut.Anchored n,
      2 ≤ b → b ≤ p → False := by
    intro b hb h2 hbp
    by_cases hlt : b < p
    · rcases hprefix b hb (by omega) with hz | h1 <;> omega
    · have hb_eq : b = p := by omega
      exact hnotselected (hb_eq ▸ hb)
  have hdiv := no_early_forces_atomic_divisor n p hpn hno p hp (Nat.le_refl p)
  exact hnot hdiv

#print axioms positive_mem_candidates
#print axioms atomic_distinct_coprime
#print axioms no_early_forces_atomic_divisor
#print axioms primorial_factor_pairwise
#print axioms primorial_dvd_of_atomic_divisors
#print axioms anchored_prefix_rigidity
#print axioms no_one_owner_below_primorial_height
#print axioms first_missing_atomic_selected

end ChronologicalCover
