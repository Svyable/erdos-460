module
public import Finite

@[expose] public section
namespace Erdos460.PrimorialShifts

/-- The repo's rough predicate, with the exceptional translate (1) absorbed
by the small-prime exclusion condition. -/
theorem rough_iff_no_small_prime {m d : ℕ} :
    Rough m d ↔ ∀ q : ℕ, q.Prime → q ≤ d → ¬ q ∣ m := by
  constructor
  · intro hr q hq hqd hqm
    rcases hr with rfl | h
    · exact hq.ne_one (Nat.dvd_one.mp hqm)
    · exact (not_lt_of_ge hqd) (h q hq hqm)
  · intro h
    exact Or.inr fun q hq hqm => lt_of_not_ge fun hqd => h q hq hqd hqm

/-- A prime immediately to the left of the centre supplies a candidate
offset at any intervening endpoint. It can fail only because of a small
prime missing from the centre, and every such blocker is sufficient. -/
theorem backward_prime_iff {P h p : ℕ} (hp : p.Prime)
    (hh : 0 < h) (hhp : h < p) (hpP : p < P) :
    Rough ((P - h) - (p - h)) (p - h) ↔
      ∀ q : ℕ, q.Prime → q ≤ p - h → ¬ q ∣ P → ¬ q ∣ P - p := by
  rw [show (P - h) - (p - h) = P - p by omega, rough_iff_no_small_prime]
  constructor
  · intro hr q hq hqd _
    exact hr q hq hqd
  · intro hr q hq hqd hqsub
    by_cases hqP : q ∣ P
    · have hqp := Nat.dvd_sub hqP hqsub
      rw [show P - (P - p) = p by omega] at hqp
      rcases (Nat.dvd_prime hp).mp hqp with hq1 | hqeq
      · exact hq.ne_one hq1
      · omega
    · exact hr q hq hqd hqP hqsub

/-- If all small primes divide the centre, every such prime offset survives. -/
theorem backward_prime_survives {P h p : ℕ} (hp : p.Prime)
    (hh : 0 < h) (hhp : h < p) (hpP : p < P)
    (hP : ∀ q : ℕ, q.Prime → q ≤ p - h → q ∣ P) :
    Rough ((P - h) - (p - h)) (p - h) :=
  (backward_prime_iff hp hh hhp hpP).mpr fun q hq hqd hmiss =>
    False.elim (hmiss (hP q hq hqd))

/-- The entire forward band from (h+2) through the covered cutoff is empty. -/
theorem forward_dead_band {P h d : ℕ} (hhd : h + 2 ≤ d)
    (hP : ∀ q : ℕ, q.Prime → q ≤ d → q ∣ P) :
    ¬ Rough (P + h - d) d := by
  intro hr
  obtain ⟨q, hq, hqdiff⟩ :=
    Nat.exists_prime_and_dvd (show d - h ≠ 1 by omega)
  have hqd : q ≤ d :=
    (Nat.le_of_dvd (show 0 < d - h by omega) hqdiff).trans (Nat.sub_le d h)
  have hqR := Nat.dvd_sub (hP q hq hqd) hqdiff
  rw [show P - (d - h) = P + h - d by omega] at hqR
  exact (rough_iff_no_small_prime.mp hr) q hq hqd hqR

/-- If the centre is periodic through offset (d), the strict early prefix
of a forward shift is exactly the prefix at the smaller endpoint. -/
theorem forward_prefix {P h d : ℕ} (hd : d < h)
    (hP : ∀ q : ℕ, q.Prime → q ≤ d → q ∣ P) :
    Rough (P + h - d) d ↔ Rough (h - d) d := by
  simp only [rough_iff_no_small_prime]
  have he : P + h - d = (h - d) + P := by omega
  rw [he]
  constructor
  · intro hr q hq hqd hdvd
    exact hr q hq hqd (Nat.dvd_add hdvd (hP q hq hqd))
  · intro hr q hq hqd hdvd
    have hs := Nat.dvd_sub hdvd (hP q hq hqd)
    exact hr q hq hqd (by simpa using hs)

/-- A complementary multiplier can absorb missing small primes. The offset
must still be less than the chosen prime, so this is a local repair and
does not assert an aggregate lower bound. -/
theorem backward_complementary_multiplier {P h a p : ℕ} (hp : p.Prime)
    (hh : h < a * p) (hpP : a * p < P) (hd : a * p - h < p)
    (hcover : ∀ q : ℕ, q.Prime → q ≤ a * p - h → (q ∣ a ↔ ¬ q ∣ P)) :
    Rough ((P - h) - (a * p - h)) (a * p - h) := by
  rw [show (P - h) - (a * p - h) = P - a * p by omega, rough_iff_no_small_prime]
  intro q hq hqd hqsub
  have hc := hcover q hq hqd
  by_cases hqP : q ∣ P
  · have hqap := Nat.dvd_sub hqP hqsub
    rw [show P - (P - a * p) = a * p by omega] at hqap
    rcases hq.dvd_mul.mp hqap with hqa | hqp
    · exact hc.mp hqa hqP
    · rcases (Nat.dvd_prime hp).mp hqp with hq1 | hqeq
      · exact hq.ne_one hq1
      · omega
  · have hqa := hc.mpr hqP
    have hqap : q ∣ a * p := dvd_mul_of_dvd_left hqa p
    have hall := Nat.dvd_add hqsub hqap
    rw [show P - a * p + a * p = P by omega] at hall
    exact hqP hall

/-- The multiplier spends window width: every repaired offset (d)
satisfies (a d < h+d), hence ((a-1)d<h) for (a>0). -/
theorem multiplier_offset_budget {a p h : ℕ} (ha : 0 < a) (hh : h ≤ a * p)
    (hd : a * p - h < p) : a * (a * p - h) < h + (a * p - h) := by
  have hlt := Nat.mul_lt_mul_of_pos_left hd ha
  have he : h + (a * p - h) = a * p := by omega
  rwa [he]

open scoped BigOperators

/-- A finite packet of successful prime probes pays its prime harmonic
mass into the actual repo rough sum, with no double counting. -/
theorem backward_prime_packet_le_weight {P h : ℕ} {S : Finset ℕ}
    (hh : 0 < h)
    (hS : ∀ p ∈ S, p.Prime ∧ h < p ∧ p < P ∧
      (∀ q : ℕ, q.Prime → q ≤ p - h → ¬ q ∣ P → ¬ q ∣ P - p)) :
    (∑ p ∈ S, (1 : ℝ) / p) ≤ weight (P - h) (roughSet (P - h)) := by
  classical
  have hinj : ∀ p ∈ S, ∀ r ∈ S, P - p = P - r → p = r := by
    intro p hp r hr he
    have hpP := (hS p hp).2.2.1
    have hrP := (hS r hr).2.2.1
    omega
  have hsubset : S.image (fun p => P - p) ⊆ roughSet (P - h) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpprime, hhp, hpP, hfree⟩ := hS p hp
    have hcut : P - h - (P - p) = p - h := by omega
    have hr := (backward_prime_iff hpprime hh hhp hpP).mpr hfree
    rw [show P - h - (p - h) = P - p by omega] at hr
    unfold roughSet
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr (by omega), by simpa only [hcut] using hr⟩
  calc
    (∑ p ∈ S, (1 : ℝ) / p) ≤
        ∑ p ∈ S, 1 / ((P - h - (P - p) : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨_, hhp, hpP, _⟩ := hS p hp
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < P - h - (P - p) by omega)
      · exact_mod_cast (show P - h - (P - p) ≤ p by omega)
    _ = weight (P - h) (S.image (fun p => P - p)) := by
      unfold weight
      exact (Finset.sum_image (f := fun x : ℕ => (1 : ℝ) / ((P - h - x : ℕ) : ℝ)) hinj).symm
    _ ≤ weight (P - h) (roughSet (P - h)) := by
      unfold weight
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
        intro x _ _
        positivity)

/-- The only survivor above the diagonal inside the periodic band. -/
theorem forward_unit {P h : ℕ} (hP2 : 2 ≤ P)
    (hP : ∀ q : ℕ, q.Prime → q ≤ h + 1 → q ∣ P) :
    Rough (P + h - (h + 1)) (h + 1) := by
  rw [show P + h - (h + 1) = P - 1 by omega, rough_iff_no_small_prime]
  intro q hq hqd hqsub
  have h1 := Nat.dvd_sub (hP q hq hqd) hqsub
  rw [show P - (P - 1) = 1 by omega] at h1
  exact hq.ne_one (Nat.dvd_one.mp h1)

theorem forward_diagonal_not_rough {P h : ℕ} (hh : 2 ≤ h) (hP : 2 ∣ P) :
    ¬ Rough (P + h - h) h := by
  simp only [Nat.add_sub_cancel, rough_iff_no_small_prime]
  intro hr
  exact hr 2 Nat.prime_two hh hP

/-- Exact forward prefix classification, including the diagonal and the
unit just beyond it. No heuristic about prime distribution is used. -/
theorem forward_iff {P h d : ℕ} (hh : 2 ≤ h) (h2 : 2 ∣ P) (hP2 : 2 ≤ P)
    (hP : ∀ q : ℕ, q.Prime → q ≤ d → q ∣ P) :
    Rough (P + h - d) d ↔ (d < h ∧ Rough (h - d) d) ∨ d = h + 1 := by
  by_cases hlt : d < h
  · simpa [hlt, show d ≠ h + 1 by omega] using (forward_prefix hlt hP)
  · by_cases hdiag : d = h
    · subst d
      simpa [hlt] using forward_diagonal_not_rough hh h2
    · by_cases hunit : d = h + 1
      · subst d
        simpa using forward_unit hP2 hP
      · simpa [hlt, hunit] using
          (forward_dead_band (P := P) (h := h) (d := d) (by omega) hP)

/-- For an odd centre, every odd prime probe at cutoff at least two is
lost to the same obstruction. One missing prime can wipe out a whole
family, not just one candidate. -/
theorem missing_two_kills_odd_prime_probe {P p d : ℕ} (hpP : p < P)
    (hd : 2 ≤ d) (hPodd : P % 2 = 1) (hodd : p % 2 = 1) :
    ¬ Rough (P - p) d := by
  intro hr
  exact (rough_iff_no_small_prime.mp hr) 2 Nat.prime_two hd (by omega)

/-- A centre missing two really can lose a prime probe. -/
example : ¬ Rough (105 - 7) (7 - 3) := by
  intro hr
  exact (rough_iff_no_small_prime.mp hr) 2 Nat.prime_two (by decide) (by decide)

/-- The complementary factor two repairs that defect at another endpoint. -/
example : Rough ((105 - 10) - (2 * 7 - 10)) (2 * 7 - 10) := by
  apply backward_complementary_multiplier (p := 7) (a := 2) <;> try decide
  intro q hq hqd
  have hlo := hq.two_le
  interval_cases q <;> norm_num at *

#print axioms rough_iff_no_small_prime
#print axioms backward_prime_iff
#print axioms backward_prime_survives
#print axioms backward_prime_packet_le_weight
#print axioms backward_complementary_multiplier
#print axioms multiplier_offset_budget
#print axioms forward_dead_band
#print axioms forward_prefix
#print axioms forward_unit
#print axioms forward_diagonal_not_rough
#print axioms forward_iff
#print axioms missing_two_kills_odd_prime_probe
end Erdos460.PrimorialShifts
