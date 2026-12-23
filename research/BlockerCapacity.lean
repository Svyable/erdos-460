import research.GapMass

/-!
# Corrected blocker capacity and the forced-weight dual

Erdős 460(iii). After the square-window blocker localization of
`research/GapMass.lean` and the rough-blocker falsifier at `n = 32`,
`p = 3`, `r = 7`, `q = 5`, kill capacity must price **all** prime
nondivisors in `[p, X)`, not rough blockers only.

This file proves the exact killed-prime dichotomy, the odd-prime
residue-class spacing bound, the divisor-product height cost, the
resulting counting capacity and survivor corollary, and the
reciprocal-weight dual lower bound on `ProblemSpec.forcedWeight n`.

The theorems are finite and elementary. They do not settle part (iii):
the remaining wall is summing or iterating this capacity across
successive bands, or coupling `Q` and `D` against `π(p²) - π(p)`.
-/

open scoped BigOperators
open Erdos460
namespace Erdos460.BlockerCapacity

/-- Prime offsets in the open window `(p, X)`. -/
def primesIn (p X : ℕ) : Finset ℕ :=
  (Finset.Ioo p X).filter Nat.Prime

/-- Divisor-killed primes `D(n, p, X)`: primes in `(p, X)` that divide `n`. -/
def divisorKilled (n p X : ℕ) : Finset ℕ :=
  (primesIn p X).filter fun r => r ∣ n

/-- Prime nondivisors `Q(n, p, X)`: primes in `[p, X)` that do not divide `n`. -/
def primeNondivisors (n p X : ℕ) : Finset ℕ :=
  (Finset.Ico p X).filter fun q => q.Prime ∧ ¬ q ∣ n

/-- Residue fiber of a modulus `q`: primes `r ∈ (q, X)` with `q ∣ n - r`. -/
def residueFiber (n q X : ℕ) : Finset ℕ :=
  (Finset.Ioo q X).filter fun r => r.Prime ∧ q ∣ n - r

/-- Killed prime offsets in `(p, X)`: the translate `n - r` is not rough. -/
noncomputable def killedPrimes (n p X : ℕ) : Finset ℕ := by
  classical
  exact (primesIn p X).filter fun r => n - r ∉ roughSet n

/-- Surviving prime offsets in `(p, X)`: the translate `n - r` is rough. -/
noncomputable def survivingPrimes (n p X : ℕ) : Finset ℕ := by
  classical
  exact (primesIn p X).filter fun r => n - r ∈ roughSet n

lemma mem_primesIn {p X r : ℕ} :
    r ∈ primesIn p X ↔ p < r ∧ r < X ∧ r.Prime := by
  simp [primesIn, Finset.mem_filter, Finset.mem_Ioo, and_assoc]

lemma mem_divisorKilled {n p X r : ℕ} :
    r ∈ divisorKilled n p X ↔ p < r ∧ r < X ∧ r.Prime ∧ r ∣ n := by
  simp [divisorKilled, mem_primesIn, Finset.mem_filter, and_assoc]

lemma mem_primeNondivisors {n p X q : ℕ} :
    q ∈ primeNondivisors n p X ↔ p ≤ q ∧ q < X ∧ q.Prime ∧ ¬ q ∣ n := by
  simp [primeNondivisors, Finset.mem_filter, Finset.mem_Ico, and_assoc]

lemma mem_residueFiber {n q X r : ℕ} :
    r ∈ residueFiber n q X ↔ q < r ∧ r < X ∧ r.Prime ∧ q ∣ n - r := by
  simp [residueFiber, Finset.mem_filter, Finset.mem_Ioo, and_assoc]

lemma mem_killedPrimes {n p X r : ℕ} :
    r ∈ killedPrimes n p X ↔
      p < r ∧ r < X ∧ r.Prime ∧ n - r ∉ roughSet n := by
  classical
  simp [killedPrimes, mem_primesIn, Finset.mem_filter, and_assoc]

lemma mem_survivingPrimes {n p X r : ℕ} :
    r ∈ survivingPrimes n p X ↔
      p < r ∧ r < X ∧ r.Prime ∧ n - r ∈ roughSet n := by
  classical
  simp [survivingPrimes, mem_primesIn, Finset.mem_filter, and_assoc]

/-! ## 1. Exact killed-prime dichotomy -/

/-- A killed prime offset `r > p` is either divisor-killed (`r ∣ n`) or
residue-blocked by a strictly smaller prime nondivisor `q ∈ [p, r)`.
No prime below `p` can block, and a non-self blocker cannot divide `n`.
This is the corrected form of the square-window budget: the blocker
need not itself be rough (`not_exists_rough_blocker_32`). -/
theorem killed_prime_dichotomy {n p r : ℕ}
    (hp : p.Prime) (_hpn : ¬ p ∣ n)
    (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hr : r.Prime) (hpr : p < r) (hrn : r < n)
    (hnot : n - r ∉ roughSet n) :
    r ∣ n ∨
      ∃ q : ℕ, q.Prime ∧ ¬ q ∣ n ∧ p ≤ q ∧ q < r ∧ q ∣ n - r := by
  have hrn' : r ≤ n := le_of_lt hrn
  have := hp.two_le
  by_cases hd : r ∣ n
  · exact Or.inl hd
  right
  obtain ⟨q, hq, hpq, hqr, hdiv⟩ :=
    GapMass.exists_blocker_of_prime_not_mem_roughSet hmin hr hpr hrn hnot
  have hne : q ≠ r := by
    intro he
    subst he
    apply hd
    have h := Nat.dvd_add hdiv (Nat.dvd_refl q)
    rwa [show n - q + q = n by omega] at h
  have hlt : q < r := lt_of_le_of_ne hqr hne
  exact ⟨q, hq, GapMass.blocker_not_dvd_n_of_lt hq hr hlt hdiv hrn',
    hpq, hlt, hdiv⟩

/-! ## 2. Odd-prime residue-class capacity -/

/-- Distinct primes in one odd residue class are spaced by at least `2q`.
If `q ≥ 3` is odd and `q` divides both `n - r₁` and `n - r₂`, then both
primes are odd and, when `r₁ < r₂ ≤ n`, one has `2q ∣ r₂ - r₁`. -/
theorem two_mul_dvd_sub_of_odd_residue {q n r₁ r₂ : ℕ}
    (hqodd : Odd q) (hq3 : 3 ≤ q)
    (hr1 : r₁.Prime) (hr2 : r₂.Prime)
    (hqr1 : q < r₁) (hqr2 : q < r₂)
    (hd1 : q ∣ n - r₁) (hd2 : q ∣ n - r₂)
    (hlt : r₁ < r₂) (hr2n : r₂ ≤ n) :
    Odd r₁ ∧ Odd r₂ ∧ 2 * q ∣ r₂ - r₁ := by
  have hr1o : Odd r₁ := hr1.odd_of_ne_two (by omega)
  have hr2o : Odd r₂ := hr2.odd_of_ne_two (by omega)
  have hr1n : r₁ ≤ n := le_trans (le_of_lt hlt) hr2n
  have hqd : q ∣ r₂ - r₁ := by
    have h := Nat.dvd_sub hd1 hd2
    rwa [show n - r₁ - (n - r₂) = r₂ - r₁ by omega] at h
  have h2d : 2 ∣ r₂ - r₁ := by
    obtain ⟨a, ha⟩ := hr1o
    obtain ⟨b, hb⟩ := hr2o
    exact ⟨b - a, by omega⟩
  have hcop : Nat.Coprime 2 q :=
    (Nat.coprime_two_left).mpr hqodd
  exact ⟨hr1o, hr2o, hcop.mul_dvd_of_dvd_of_dvd h2d hqd⟩

/-- Counting bound for an odd residue class of primes in `(q, X)`.
The fiber may be empty, and the interval is empty when `X ≤ q + 1`;
in both cases the left-hand side is `0`. Otherwise the primes of the
fiber form an arithmetic progression of difference at least `2q`
inside `[q + 1, X - 1]`, hence there are at most
`(X - 1 - q) / (2q) + 1` of them. -/
theorem card_odd_primes_in_residue_class_le {q n X : ℕ}
    (hqodd : Odd q) (hq3 : 3 ≤ q) (hXn : X ≤ n) :
    (residueFiber n q X).card ≤ (X - 1 - q) / (2 * q) + 1 := by
  classical
  set S := residueFiber n q X
  by_cases hS : S.Nonempty
  · let r0 := S.min' hS
    have hr0S : r0 ∈ S := S.min'_mem hS
    have hr0 : r0.Prime ∧ q < r0 ∧ r0 < X ∧ q ∣ n - r0 := by
      have := (mem_residueFiber (n := n) (q := q) (X := X) (r := r0)).mp hr0S
      exact ⟨this.2.2.1, this.1, this.2.1, this.2.2.2⟩
    let f : ℕ → ℕ := fun r => (r - r0) / (2 * q)
    have hf_inj : Set.InjOn f S := by
      intro a ha b hb hf
      have ha' : a.Prime ∧ q < a ∧ a < X ∧ q ∣ n - a := by
        have := (mem_residueFiber (n := n) (q := q) (X := X) (r := a)).mp ha
        exact ⟨this.2.2.1, this.1, this.2.1, this.2.2.2⟩
      have hb' : b.Prime ∧ q < b ∧ b < X ∧ q ∣ n - b := by
        have := (mem_residueFiber (n := n) (q := q) (X := X) (r := b)).mp hb
        exact ⟨this.2.2.1, this.1, this.2.1, this.2.2.2⟩
      have ha0 : r0 ≤ a := S.min'_le a ha
      have hb0 : r0 ≤ b := S.min'_le b hb
      have hda : 2 * q ∣ a - r0 := by
        rcases eq_or_lt_of_le ha0 with he | hlt
        · simp [he]
        · exact (two_mul_dvd_sub_of_odd_residue hqodd hq3 hr0.1 ha'.1
            hr0.2.1 ha'.2.1 hr0.2.2.2 ha'.2.2.2 hlt
            (le_trans (le_of_lt ha'.2.2.1) hXn)).2.2
      have hdb : 2 * q ∣ b - r0 := by
        rcases eq_or_lt_of_le hb0 with he | hlt
        · simp [he]
        · exact (two_mul_dvd_sub_of_odd_residue hqodd hq3 hr0.1 hb'.1
            hr0.2.1 hb'.2.1 hr0.2.2.2 hb'.2.2.2 hlt
            (le_trans (le_of_lt hb'.2.2.1) hXn)).2.2
      have : a - r0 = b - r0 := by
        have := congrArg (fun t => t * (2 * q)) hf
        simpa [f, Nat.div_mul_cancel hda, Nat.div_mul_cancel hdb] using this
      omega
    have hf_range : ∀ r ∈ S, f r < (X - 1 - r0) / (2 * q) + 1 := by
      intro r hr
      have hr' : r.Prime ∧ q < r ∧ r < X ∧ q ∣ n - r := by
        have := (mem_residueFiber (n := n) (q := q) (X := X) (r := r)).mp hr
        exact ⟨this.2.2.1, this.1, this.2.1, this.2.2.2⟩
      have hrX : r ≤ X - 1 := Nat.le_pred_of_lt hr'.2.2.1
      have hdiff : r - r0 ≤ X - 1 - r0 := Nat.sub_le_sub_right hrX r0
      have : f r ≤ (X - 1 - r0) / (2 * q) :=
        Nat.div_le_div_right hdiff
      exact Nat.lt_succ_of_le this
    have hcard : S.card ≤ ((X - 1 - r0) / (2 * q) + 1) := by
      have himg : S.image f ⊆ Finset.range ((X - 1 - r0) / (2 * q) + 1) := by
        intro k hk
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (hf_range r hr)
      have := Finset.card_le_card himg
      rwa [Finset.card_image_of_injOn hf_inj, Finset.card_range] at this
    have hspan : X - 1 - r0 ≤ X - 1 - q :=
      Nat.sub_le_sub_left hr0.2.1.le _
    have hdiv : (X - 1 - r0) / (2 * q) ≤ (X - 1 - q) / (2 * q) :=
      Nat.div_le_div_right hspan
    exact hcard.trans (Nat.add_le_add_right hdiv 1)
  · have : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
    simp [S, this]

/-- Empty-interval edge: if `X ≤ q + 1` the residue fiber is empty. -/
theorem residueFiber_eq_empty_of_le_succ {n q X : ℕ} (hX : X ≤ q + 1) :
    residueFiber n q X = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hr).1)
  omega

/-! ## 3. Divisor-product height cost -/

/-- The product of a finite set of distinct primes divides `n` as soon as
each prime divides `n`. -/
theorem prod_primes_dvd {s : Finset ℕ} {n : ℕ}
    (hp : ∀ r ∈ s, r.Prime) (hd : ∀ r ∈ s, r ∣ n) :
    (∏ r ∈ s, r) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hnot ih =>
    have hr : r.Prime := hp r (Finset.mem_insert_self _ _)
    have hs : ∀ t ∈ s, t.Prime := fun t ht =>
      hp t (Finset.mem_insert_of_mem ht)
    have hsd : ∀ t ∈ s, t ∣ n := fun t ht =>
      hd t (Finset.mem_insert_of_mem ht)
    have hcop : r.Coprime (∏ t ∈ s, t) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro t ht
      exact (Nat.coprime_primes hr (hs t ht)).mpr
        (fun he => hnot (he ▸ ht))
    rw [Finset.prod_insert hnot]
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hd r (Finset.mem_insert_self _ _)) (ih hs hsd)

/-- Height cost of divisor-killed primes: the product of `D(n, p, X)`
divides `n`. Consequently, when `0 < n`,
`p ^ |D| ≤ ∏ D ≤ n`. Each divisor-killed prime therefore consumes a
multiplicative factor at least `p` of the endpoint. -/
theorem prod_divisor_killed_dvd (n p X : ℕ) :
    (∏ r ∈ divisorKilled n p X, r) ∣ n :=
  prod_primes_dvd
    (fun _ hr => ((mem_divisorKilled).mp hr).2.2.1)
    (fun _ hr => ((mem_divisorKilled).mp hr).2.2.2)

theorem pow_card_le_prod_divisor_killed {n p X : ℕ} (_hp : 0 < p) :
    p ^ (divisorKilled n p X).card ≤ ∏ r ∈ divisorKilled n p X, r := by
  have hle : ∀ r ∈ divisorKilled n p X, p ≤ r := by
    intro r hr
    have := Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
    exact le_of_lt this.1
  simpa [Finset.prod_const] using
    Finset.pow_card_le_prod (divisorKilled n p X) (fun r => r) p hle

theorem prod_divisor_killed_le {n p X : ℕ} (hn : 0 < n) :
    (∏ r ∈ divisorKilled n p X, r) ≤ n :=
  Nat.le_of_dvd hn (prod_divisor_killed_dvd n p X)

theorem pow_card_divisor_killed_le {n p X : ℕ}
    (hp : 0 < p) (hn : 0 < n) :
    p ^ (divisorKilled n p X).card ≤ n :=
  (pow_card_le_prod_divisor_killed hp).trans (prod_divisor_killed_le hn)

/-! ## 4. Master blocker capacity and the survivor theorem -/

/-- Every killed prime in `(p, X)` is either divisor-killed or lies in the
residue fiber of some prime nondivisor `q ∈ Q(n, p, X)`. -/
theorem killedPrimes_subset_union {n p X : ℕ}
    (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hXn : X ≤ n) :
    killedPrimes n p X ⊆
      divisorKilled n p X ∪
        (primeNondivisors n p X).biUnion fun q => residueFiber n q X := by
  classical
  intro r hr
  obtain ⟨hpr, hrX, hrP, hnot⟩ := (mem_killedPrimes).mp hr
  have hrn : r < n := lt_of_lt_of_le hrX hXn
  rcases killed_prime_dichotomy hp hpn hmin hrP hpr hrn hnot with hd | ⟨q, hq, hqn, hpq, hqr, hdiv⟩
  · exact Finset.mem_union_left _ ((mem_divisorKilled).mpr ⟨hpr, hrX, hrP, hd⟩)
  · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
    refine ⟨q, (mem_primeNondivisors).mpr ⟨hpq, lt_trans hqr hrX, hq, hqn⟩, ?_⟩
    exact (mem_residueFiber).mpr ⟨hqr, hrX, hrP, hdiv⟩

/-- Master counting capacity. For an odd least prime nondivisor `p ≥ 3`
and a cutoff `X ≤ n`, the number of killed primes in `(p, X)` is at most
`|D|` plus the sum of the odd residue-class capacities of the prime
nondivisors `q ∈ Q`. The `2q` spacing is essential: every such `q` is
odd, so two blocked primes differ by a multiple of `2q`. -/
theorem killed_primes_card_le {n p X : ℕ}
    (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hpodd : Odd p) (hXn : X ≤ n) :
    (killedPrimes n p X).card ≤
      (divisorKilled n p X).card +
        ∑ q ∈ primeNondivisors n p X, ((X - 1 - q) / (2 * q) + 1) := by
  classical
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    have : p ≠ 2 := by
      intro h
      subst h
      exact (Nat.not_odd_iff_even.mpr even_two) hpodd
    omega
  have hsub := killedPrimes_subset_union hp hpn hmin hXn
  have hU : (killedPrimes n p X).card ≤
      (divisorKilled n p X).card +
        ((primeNondivisors n p X).biUnion fun q => residueFiber n q X).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hB :
      ((primeNondivisors n p X).biUnion fun q => residueFiber n q X).card ≤
        ∑ q ∈ primeNondivisors n p X, (residueFiber n q X).card :=
    Finset.card_biUnion_le
  have hF : ∑ q ∈ primeNondivisors n p X, (residueFiber n q X).card ≤
      ∑ q ∈ primeNondivisors n p X, ((X - 1 - q) / (2 * q) + 1) := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hpq, _, hqP, _⟩ := (mem_primeNondivisors).mp hq
    have hq3 : 3 ≤ q := le_trans hp3 hpq
    have hqodd : Odd q := hqP.odd_of_ne_two (by omega)
    exact card_odd_primes_in_residue_class_le hqodd hq3 hXn
  exact hU.trans (Nat.add_le_add_left (hB.trans hF) _)

/-- Survivor corollary: if the prime window `(p, X)` is strictly larger
than the blocker capacity, some prime offset in the window is rough. -/
theorem exists_rough_prime_of_capacity_lt {n p X : ℕ}
    (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hpodd : Odd p) (hXn : X ≤ n)
    (hcap : (divisorKilled n p X).card +
        ∑ q ∈ primeNondivisors n p X, ((X - 1 - q) / (2 * q) + 1) <
          (primesIn p X).card) :
    ∃ r ∈ primesIn p X, r.Prime ∧ n - r ∈ roughSet n := by
  classical
  by_contra hnone
  push Not at hnone
  have hkill : primesIn p X ⊆ killedPrimes n p X := by
    intro r hr
    obtain ⟨hpr, hrX, hrP⟩ := (mem_primesIn).mp hr
    refine (mem_killedPrimes).mpr ⟨hpr, hrX, hrP, ?_⟩
    exact hnone r hr hrP
  have hcard : (primesIn p X).card ≤ (killedPrimes n p X).card :=
    Finset.card_le_card hkill
  have hle := killed_primes_card_le hp hpn hmin hpodd hXn
  omega

/-! ## 5. Adversary's dual: reciprocal-weight lower bound -/

lemma sum_biUnion_le_sum_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (t : ι → Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hnot ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hnot]
    have hsplit :
        ∑ x ∈ t i ∪ s.biUnion t, f x ≤
          ∑ x ∈ t i, f x + ∑ x ∈ s.biUnion t, f x := by
      have hinter : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x :=
        Finset.sum_nonneg fun x _ => hf x
      have := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      linarith
    linarith [ih]

lemma reciprocal_nonneg (r : ℕ) : (0 : ℝ) ≤ 1 / (r : ℝ) := by
  positivity

/-- The top translate and the least-nondivisor translate are disjoint from
every later surviving prime translate in `(p, X)`. -/
theorem top_and_p_disjoint_survivors {n p X r : ℕ}
    (hp : 2 ≤ p) (hpr : p < r) (hrX : r < X) (hXn : X ≤ n) :
    n - 1 ≠ n - r ∧ n - p ≠ n - r := by
  constructor <;> omega

/-- Weighted dual. After paying the always-rough offsets `1` and `p`,
every surviving prime in `(p, X)` contributes its reciprocal. Killed
primes are charged either to `D` or to a residue fiber, so
`forcedWeight n` is at least the prime-window harmonic mass minus those
two charges. Fibers may overlap, which only weakens the lower bound. -/
theorem forcedWeight_ge_prime_sum_sub_blockers {n p X : ℕ}
    (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hpX : p < X) (hXn : X ≤ n) :
    1 + 1 / (p : ℝ) +
        ∑ r ∈ primesIn p X, (1 : ℝ) / (r : ℝ) -
        ∑ r ∈ divisorKilled n p X, (1 : ℝ) / (r : ℝ) -
        ∑ q ∈ primeNondivisors n p X,
          ∑ r ∈ residueFiber n q X, (1 : ℝ) / (r : ℝ)
      ≤ ProblemSpec.forcedWeight n := by
  classical
  have hp2 := hp.two_le
  have hpn' : p < n := lt_of_lt_of_le hpX hXn
  have htop : n - 1 ∈ roughSet n := GapMass.top_mem_roughSet (by omega)
  have hp_mem : n - p ∈ roughSet n :=
    GapMass.sub_least_nondivisor_mem_roughSet hp hpn hmin hpn'
  let S := survivingPrimes n p X
  let T := S.image fun r => n - r
  have hTsub : T ⊆ roughSet n := by
    intro m hm
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
    exact ((mem_survivingPrimes).mp hr).2.2.2
  have hdisj : Disjoint ({n - 1, n - p} : Finset ℕ) T := by
    refine Finset.disjoint_left.mpr ?_
    intro m hm hmT
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmT
    obtain ⟨hpr, hrX, _, _⟩ := (mem_survivingPrimes).mp hr
    have := top_and_p_disjoint_survivors hp2 hpr hrX hXn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact this.1 h.symm
    · exact this.2 h.symm
  have hsub : ({n - 1, n - p} : Finset ℕ) ∪ T ⊆ roughSet n :=
    Finset.union_subset
      (by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact htop
        · exact hp_mem)
      hTsub
  have hinj : Set.InjOn (fun r => n - r) S := by
    intro a ha b hb he
    have haX := ((mem_survivingPrimes).mp ha).2.1
    have hbX := ((mem_survivingPrimes).mp hb).2.1
    have han : a < n := lt_of_lt_of_le haX hXn
    have hbn : b < n := lt_of_lt_of_le hbX hXn
    have he' : n - a = n - b := he
    omega
  have hsumT :
      ∑ m ∈ T, (1 : ℝ) / ((n - m : ℕ) : ℝ) =
        ∑ r ∈ S, (1 : ℝ) / (r : ℝ) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro r hr
    have hrX := ((mem_survivingPrimes).mp hr).2.1
    have : r < n := lt_of_lt_of_le hrX hXn
    rw [show n - (n - r) = r by omega]
  have hpair :
      ∑ m ∈ ({n - 1, n - p} : Finset ℕ), (1 : ℝ) / ((n - m : ℕ) : ℝ) =
        1 + 1 / (p : ℝ) := by
    rw [Finset.sum_pair (by omega : n - 1 ≠ n - p),
      show n - (n - 1) = 1 by omega, show n - (n - p) = p by omega]
    norm_num
  have hforced :
      1 + 1 / (p : ℝ) + ∑ r ∈ S, (1 : ℝ) / (r : ℝ) ≤
        ProblemSpec.forcedWeight n := by
    unfold ProblemSpec.forcedWeight weight
    have hsumU :
        ∑ m ∈ ({n - 1, n - p} : Finset ℕ) ∪ T,
            (1 : ℝ) / ((n - m : ℕ) : ℝ) =
          1 + 1 / (p : ℝ) + ∑ r ∈ S, (1 : ℝ) / (r : ℝ) := by
      rw [Finset.sum_union hdisj, hpair, hsumT]
    rw [← hsumU]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun m _ _ => by positivity)
  have hpart : primesIn p X = S ∪ killedPrimes n p X := by
    ext r
    constructor
    · intro hr
      by_cases hmem : n - r ∈ roughSet n
      · exact Finset.mem_union_left _ ((mem_survivingPrimes).mpr
          ⟨((mem_primesIn).mp hr).1, ((mem_primesIn).mp hr).2.1,
            ((mem_primesIn).mp hr).2.2, hmem⟩)
      · exact Finset.mem_union_right _ ((mem_killedPrimes).mpr
          ⟨((mem_primesIn).mp hr).1, ((mem_primesIn).mp hr).2.1,
            ((mem_primesIn).mp hr).2.2, hmem⟩)
    · intro hr
      rcases Finset.mem_union.mp hr with h | h
      · exact (mem_primesIn).mpr
          ⟨((mem_survivingPrimes).mp h).1, ((mem_survivingPrimes).mp h).2.1,
            ((mem_survivingPrimes).mp h).2.2.1⟩
      · exact (mem_primesIn).mpr
          ⟨((mem_killedPrimes).mp h).1, ((mem_killedPrimes).mp h).2.1,
            ((mem_killedPrimes).mp h).2.2.1⟩
  have hdisjSK : Disjoint S (killedPrimes n p X) := by
    refine Finset.disjoint_left.mpr ?_
    intro r hrS hrK
    exact ((mem_killedPrimes).mp hrK).2.2.2 ((mem_survivingPrimes).mp hrS).2.2.2
  have hsumP :
      ∑ r ∈ primesIn p X, (1 : ℝ) / (r : ℝ) =
        ∑ r ∈ S, (1 : ℝ) / (r : ℝ) +
          ∑ r ∈ killedPrimes n p X, (1 : ℝ) / (r : ℝ) := by
    rw [hpart, Finset.sum_union hdisjSK]
  have hkill_sub := killedPrimes_subset_union hp hpn hmin hXn
  have hsumK :
      ∑ r ∈ killedPrimes n p X, (1 : ℝ) / (r : ℝ) ≤
        ∑ r ∈ divisorKilled n p X, (1 : ℝ) / (r : ℝ) +
          ∑ q ∈ primeNondivisors n p X,
            ∑ r ∈ residueFiber n q X, (1 : ℝ) / (r : ℝ) := by
    have h1 :
        ∑ r ∈ killedPrimes n p X, (1 : ℝ) / (r : ℝ) ≤
          ∑ r ∈ divisorKilled n p X ∪
              (primeNondivisors n p X).biUnion (fun q => residueFiber n q X),
            (1 : ℝ) / (r : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hkill_sub
        (fun r _ _ => reciprocal_nonneg r)
    have h2 :
        ∑ r ∈ divisorKilled n p X ∪
            (primeNondivisors n p X).biUnion (fun q => residueFiber n q X),
          (1 : ℝ) / (r : ℝ) ≤
          ∑ r ∈ divisorKilled n p X, (1 : ℝ) / (r : ℝ) +
            ∑ r ∈ (primeNondivisors n p X).biUnion
                (fun q => residueFiber n q X),
              (1 : ℝ) / (r : ℝ) := by
      have hinter :
          0 ≤ ∑ r ∈ divisorKilled n p X ∩
              (primeNondivisors n p X).biUnion (fun q => residueFiber n q X),
            (1 : ℝ) / (r : ℝ) :=
        Finset.sum_nonneg fun r _ => reciprocal_nonneg r
      have := Finset.sum_union_inter
        (s₁ := divisorKilled n p X)
        (s₂ := (primeNondivisors n p X).biUnion fun q => residueFiber n q X)
        (f := fun r => (1 : ℝ) / (r : ℝ))
      linarith
    have h3 :
        ∑ r ∈ (primeNondivisors n p X).biUnion (fun q => residueFiber n q X),
          (1 : ℝ) / (r : ℝ) ≤
          ∑ q ∈ primeNondivisors n p X,
            ∑ r ∈ residueFiber n q X, (1 : ℝ) / (r : ℝ) :=
      sum_biUnion_le_sum_sum _ _ _ fun r => reciprocal_nonneg r
    linarith
  have hSge :
      ∑ r ∈ primesIn p X, (1 : ℝ) / (r : ℝ) -
          ∑ r ∈ divisorKilled n p X, (1 : ℝ) / (r : ℝ) -
          ∑ q ∈ primeNondivisors n p X,
            ∑ r ∈ residueFiber n q X, (1 : ℝ) / (r : ℝ)
        ≤ ∑ r ∈ S, (1 : ℝ) / (r : ℝ) := by
    linarith [hsumP, hsumK]
  linarith [hforced, hSge]

/-! ## 6. Concrete negative control and sharpness checks -/

/-- `#326` control, priced by the corrected capacity: at `n = 32` the
least prime nondivisor is `3`, the killed prime `r = 7` lies in the
`q = 5` fiber, and `q = 5` itself belongs to `Q(32, 3, 9)` even though
offset `5` is not rough. -/
theorem five_mem_primeNondivisors_32 :
    5 ∈ primeNondivisors 32 3 9 := by
  refine (mem_primeNondivisors).mpr ⟨by decide, by decide, by decide, by decide⟩

theorem seven_mem_residueFiber_32_five :
    7 ∈ residueFiber 32 5 9 := by
  refine (mem_residueFiber).mpr ⟨by decide, by decide, by decide, by decide⟩

theorem five_not_rough_32 : 32 - 5 ∉ roughSet 32 := by
  classical
  intro hmem
  have hrough : Rough (32 - 5) (32 - (32 - 5)) :=
    (Finset.mem_filter.mp hmem).2
  rcases hrough with h1 | hgt
  · norm_num at h1
  · have := hgt 3 (by decide) (by decide)
    norm_num at this

theorem seven_killed_32 : 32 - 7 ∉ roughSet 32 := by
  classical
  intro hmem
  have hrough : Rough (32 - 7) (32 - (32 - 7)) :=
    (Finset.mem_filter.mp hmem).2
  rcases hrough with h1 | hgt
  · norm_num at h1
  · have := hgt 5 (by decide) (by decide)
    norm_num at this

theorem killed_prime_dichotomy_32_seven :
    (7 ∣ 32) ∨
      ∃ q : ℕ, q.Prime ∧ ¬ q ∣ 32 ∧ 3 ≤ q ∧ q < 7 ∧ q ∣ 32 - 7 :=
  killed_prime_dichotomy (n := 32) (p := 3) (r := 7)
    (by decide) (by decide) (fun q hq hlt => by
      have : q = 2 := by
        have := hq.two_le
        omega
      subst q
      decide)
    (by decide) (by decide) (by decide) seven_killed_32

/-- The dichotomy's residue horn is realized by the non-rough blocker
`q = 5`, matching the `#326` falsifier. -/
theorem residue_blocker_32_seven :
    ∃ q : ℕ, q.Prime ∧ ¬ q ∣ 32 ∧ 3 ≤ q ∧ q < 7 ∧ q ∣ 32 - 7 ∧
      32 - q ∉ roughSet 32 :=
  ⟨5, by decide, by decide, by decide, by decide, by decide, five_not_rough_32⟩

/-- Empty-fiber edge of the residue-class count: `X = q + 1`. -/
example :
    (residueFiber 10 3 4).card ≤ (4 - 1 - 3) / (2 * 3) + 1 :=
  card_odd_primes_in_residue_class_le (q := 3) (n := 10) (X := 4)
    (by decide) (by decide) (by decide)

example : residueFiber 10 3 4 = ∅ :=
  residueFiber_eq_empty_of_le_succ (by decide)

/-- Load-bearing role of `D(n, p, X)`: at `n = 70` one has `p = 3` and
both primes `5, 7 ∈ (3, 9)` divide `70`. Dropping `D` leaves only the
fiber capacity of `Q = {3}`, which is `1`, while two primes are killed.
The full bound, including `|D| = 2`, remains valid. -/
theorem divisorKilled_70 : divisorKilled 70 3 9 = {5, 7} := by
  ext r
  constructor
  · intro hr
    obtain ⟨h3, h9, hp, hd⟩ := (mem_divisorKilled).mp hr
    interval_cases r <;> simp_all
  · intro hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact (mem_divisorKilled).mpr ⟨by decide, by decide, by decide, by decide⟩
    · exact (mem_divisorKilled).mpr ⟨by decide, by decide, by decide, by decide⟩

theorem primeNondivisors_70 : primeNondivisors 70 3 9 = {3} := by
  ext q
  constructor
  · intro hq
    obtain ⟨h3, h9, hp, hd⟩ := (mem_primeNondivisors).mp hq
    interval_cases q
    · simp
    · exact absurd hp (by decide)
    · exact absurd hd (by decide)
    · exact absurd hp (by decide)
    · exact absurd hd (by decide)
    · exact absurd hp (by decide)
  · intro hq
    simp only [Finset.mem_singleton] at hq
    subst hq
    exact (mem_primeNondivisors).mpr ⟨by decide, by decide, by decide, by decide⟩

theorem killedPrimes_70 : killedPrimes 70 3 9 = {5, 7} := by
  classical
  ext r
  constructor
  · intro hr
    obtain ⟨h3, h9, hp, _⟩ := (mem_killedPrimes).mp hr
    interval_cases r
    · exact absurd hp (by decide)
    · simp
    · exact absurd hp (by decide)
    · simp
    · exact absurd hp (by decide)
  · intro hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · refine (mem_killedPrimes).mpr ⟨by decide, by decide, by decide, ?_⟩
      intro hmem
      have hrough : Rough (70 - 5) (70 - (70 - 5)) :=
        (Finset.mem_filter.mp hmem).2
      rcases hrough with h1 | hgt
      · norm_num at h1
      · have := hgt 5 (by decide) (by decide)
        norm_num at this
    · refine (mem_killedPrimes).mpr ⟨by decide, by decide, by decide, ?_⟩
      intro hmem
      have hrough : Rough (70 - 7) (70 - (70 - 7)) :=
        (Finset.mem_filter.mp hmem).2
      rcases hrough with h1 | hgt
      · norm_num at h1
      · have := hgt 7 (by decide) (by decide)
        norm_num at this

/-- Dropping `D` falsifies the numerical capacity at `n = 70`: two killed
primes exceed the residue-only budget `1`. -/
theorem dropping_D_undercounts_70 :
    (∑ q ∈ primeNondivisors 70 3 9, ((9 - 1 - q) / (2 * q) + 1)) <
      (killedPrimes 70 3 9).card := by
  classical
  rw [primeNondivisors_70, killedPrimes_70]
  decide

theorem capacity_with_D_holds_70 :
    (killedPrimes 70 3 9).card ≤
      (divisorKilled 70 3 9).card +
        ∑ q ∈ primeNondivisors 70 3 9, ((9 - 1 - q) / (2 * q) + 1) :=
  killed_primes_card_le (n := 70) (p := 3) (X := 9)
    (by decide) (by decide)
    (fun q hq hlt => by
      have : q = 2 := by
        have := hq.two_le
        omega
      subst q
      decide)
    (by decide) (by decide)

end Erdos460.BlockerCapacity

#print axioms Erdos460.BlockerCapacity.killed_prime_dichotomy
#print axioms Erdos460.BlockerCapacity.two_mul_dvd_sub_of_odd_residue
#print axioms Erdos460.BlockerCapacity.card_odd_primes_in_residue_class_le
#print axioms Erdos460.BlockerCapacity.residueFiber_eq_empty_of_le_succ
#print axioms Erdos460.BlockerCapacity.prod_primes_dvd
#print axioms Erdos460.BlockerCapacity.prod_divisor_killed_dvd
#print axioms Erdos460.BlockerCapacity.pow_card_le_prod_divisor_killed
#print axioms Erdos460.BlockerCapacity.prod_divisor_killed_le
#print axioms Erdos460.BlockerCapacity.pow_card_divisor_killed_le
#print axioms Erdos460.BlockerCapacity.killedPrimes_subset_union
#print axioms Erdos460.BlockerCapacity.killed_primes_card_le
#print axioms Erdos460.BlockerCapacity.exists_rough_prime_of_capacity_lt
#print axioms Erdos460.BlockerCapacity.forcedWeight_ge_prime_sum_sub_blockers
#print axioms Erdos460.BlockerCapacity.five_mem_primeNondivisors_32
#print axioms Erdos460.BlockerCapacity.seven_mem_residueFiber_32_five
#print axioms Erdos460.BlockerCapacity.five_not_rough_32
#print axioms Erdos460.BlockerCapacity.seven_killed_32
#print axioms Erdos460.BlockerCapacity.killed_prime_dichotomy_32_seven
#print axioms Erdos460.BlockerCapacity.residue_blocker_32_seven
#print axioms Erdos460.BlockerCapacity.divisorKilled_70
#print axioms Erdos460.BlockerCapacity.primeNondivisors_70
#print axioms Erdos460.BlockerCapacity.killedPrimes_70
#print axioms Erdos460.BlockerCapacity.dropping_D_undercounts_70
#print axioms Erdos460.BlockerCapacity.capacity_with_D_holds_70
