module
public import ProblemSpec

@[expose] public section

/-! Same-endpoint rough mass: transport a translate to a later endpoint.
The loss is bounded by the shifted prime-divisor budget. This does not
assert pointwise divergence. -/

namespace Erdos460.RoughTransport

open Finset

/-- Relative roughness of a positive translate, including the unit. -/
def Rough (n a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n - a → a < p

theorem divisor_of_lost_offset {n a h p : ℕ} (ha : a < n)
    (hdiv : p ∣ n - a) (hp : a < p) (hp' : p ≤ a + h) :
    ∃ r ∈ Icc 1 h, p = a + r ∧ p ∣ n + r := by
  refine ⟨p - a, mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
  have he : n + (p - a) = (n - a) + p := by omega
  rw [he]
  exact Nat.dvd_add hdiv (dvd_refl p)

theorem transport_dichotomy {n a h : ℕ} (ha : a < n) (hr : Rough n a) :
    Rough (n + h) (a + h) ∨
      ∃ r ∈ Icc 1 h, ∃ p : ℕ, p.Prime ∧ p = a + r ∧ p ∣ n + r := by
  classical
  by_cases hs : Rough (n + h) (a + h)
  · exact Or.inl hs
  · right
    unfold Rough at hs
    push Not at hs
    obtain ⟨p, hp, hd, hle⟩ := hs
    have hd' : p ∣ n - a := by
      convert hd using 1
      omega
    obtain ⟨r, hr', he, hd''⟩ := divisor_of_lost_offset ha hd' (hr p hp hd') hle
    exact ⟨r, hr', p, hp, he, hd''⟩

/-- All potentially lost rough offsets are supported on shifted prime-divisor sets. -/
noncomputable def chargePairs (n A h : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 h).sigma (fun r => (n + r).primeFactors.filter (fun p => A < p))
    |>.map ⟨fun v => (v.1, v.2), fun x y he => by
      obtain ⟨a,b⟩ := x
      obtain ⟨c,d⟩ := y
      simp_all⟩

noncomputable def lost (n A h : ℕ) : Finset ℕ := by
  classical
  exact (Ico A n).filter (fun a => Rough n a ∧ ¬ Rough (n+h) (a+h))

theorem card_lost_le_chargePairs (n A h : ℕ) :
    (lost n A h).card ≤ (chargePairs n A h).card := by
  classical
  have hs : lost n A h ⊆ (chargePairs n A h).image (fun rp => rp.2 - rp.1) := by
    intro a ha
    have hh := mem_filter.mp ha
    have hi := mem_Ico.mp hh.1
    rcases transport_dichotomy hi.2 hh.2.1 with he | ⟨r, hr, p, hp, hpr, hpd⟩
    · exact False.elim (hh.2.2 he)
    · apply mem_image.mpr
      refine ⟨(r,p), ?_, by simp; omega⟩
      unfold chargePairs
      apply mem_map.mpr
      refine ⟨⟨r,p⟩, mem_sigma.mpr ⟨hr, mem_filter.mpr ⟨?_, by have := (mem_Icc.mp hr).1; change A < p; omega⟩⟩, rfl⟩
      exact Nat.mem_primeFactors.mpr ⟨hp, hpd, by have := (mem_Icc.mp hr).1; omega⟩
  exact (card_le_card hs).trans card_image_le

noncomputable def roughOffsets (n A : ℕ) : Finset ℕ := by
  classical
  exact (Ico A n).filter (Rough n)

noncomputable def roughTail (n A : ℕ) : ℝ :=
  ∑ a ∈ roughOffsets n A, 1 / (a : ℝ)

private theorem variation_le (a h : ℕ) (ha : 0 < a) (hh : 0 < h) :
    1 / (a : ℝ) - 1 / ((a + h : ℕ) : ℝ) ≤
      h * (1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  push_cast
  have ep (z : ℝ) (hz : 0 < z) :
      1 / (a : ℝ) - 1 / ((a : ℝ) + z) = z / (a * (a + z)) := by
    have hab : 0 < (a : ℝ) + z := by positivity
    field_simp
    ring
  rw [ep h (by positivity), ep 1 (by norm_num), mul_one_div]
  gcongr

private theorem variation_nonneg (a h : ℕ) (ha : 0 < a) :
    0 ≤ 1 / (a : ℝ) - 1 / ((a + h : ℕ) : ℝ) := by
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le
  · exact_mod_cast ha
  · exact_mod_cast Nat.le_add_right a h

theorem roughTail_le_chargePairs (n A h : ℕ) (hA : 0 < A) (hh : 0 < h) :
    roughTail n A ≤ roughTail (n+h) (A+h) +
      ((h : ℝ) + (chargePairs n A h).card) / A := by
  classical
  let s := roughOffsets n A
  let good := s.filter (fun a => Rough (n+h) (a+h))
  have hpart :
      (∑ a ∈ good, 1 / (a : ℝ)) + (∑ a ∈ lost n A h, 1 / (a : ℝ)) =
        roughTail n A := by
    simpa only [good, s, roughTail, roughOffsets, lost, filter_filter, and_comm] using
      (sum_filter_add_sum_filter_not s (fun a => Rough (n+h) (a+h))
        (fun a => 1 / (a : ℝ)))
  have hg (a : ℕ) (ha : a ∈ good) : A ≤ a ∧ a < n :=
    mem_Ico.mp (mem_filter.mp (mem_filter.mp ha).1).1
  have htranslate : good.image (· + h) ⊆ roughOffsets (n+h) (A+h) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    have hi := hg a ha
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, (mem_filter.mp ha).2⟩
  have hgood : (∑ a ∈ good, 1 / ((a+h : ℕ) : ℝ)) ≤ roughTail (n+h) (A+h) := by
    rw [← sum_image (s := good) (f := fun b : ℕ => 1 / (b : ℝ))
      (g := (· + h)) (fun a _ b _ hab => Nat.add_right_cancel hab)]
    exact sum_le_sum_of_subset_of_nonneg htranslate (fun _ _ _ => by positivity)
  have hlost :
      (∑ a ∈ lost n A h, 1 / (a : ℝ)) ≤ ((chargePairs n A h).card : ℝ) / A := by
    calc
      _ ≤ ∑ _a ∈ lost n A h, 1 / (A : ℝ) := by
        apply sum_le_sum
        intro a ha
        apply one_div_le_one_div_of_le (by exact_mod_cast hA)
        exact_mod_cast (mem_Ico.mp (mem_filter.mp ha).1).1
      _ = ((lost n A h).card : ℝ) / A := by simp [div_eq_mul_inv]
      _ ≤ _ := by gcongr; exact card_lost_le_chargePairs n A h
  have hv : (∑ a ∈ good, (1 / (a : ℝ) - 1 / ((a+h : ℕ) : ℝ))) ≤ (h : ℝ) / A := by
    by_cases hAn : A ≤ n
    · calc
        _ ≤ ∑ a ∈ good, h * (1 / (a : ℝ) - 1 / ((a+1 : ℕ) : ℝ)) :=
          sum_le_sum fun a ha => variation_le a h (lt_of_lt_of_le hA (hg a ha).1) hh
        _ ≤ ∑ a ∈ Ico A n, h * (1 / (a : ℝ) - 1 / ((a+1 : ℕ) : ℝ)) := by
          exact sum_le_sum_of_subset_of_nonneg (fun a ha => mem_Ico.mpr (hg a ha))
            (fun a ha _ => mul_nonneg (by positivity)
              (variation_nonneg a 1 (lt_of_lt_of_le hA (mem_Ico.mp ha).1)))
        _ = h * (1 / (A : ℝ) - 1 / (n : ℝ)) := by
          rw [← mul_sum]
          have ht := sum_Ico_sub (fun i : ℕ => 1 / (i : ℝ)) hAn
          rw [sum_sub_distrib] at ht ⊢
          congr 1
          linarith
        _ ≤ _ := by
          simpa only [div_eq_mul_inv, one_mul] using
            (mul_le_mul_of_nonneg_left
              (sub_le_self (1 / (A : ℝ)) (show 0 ≤ 1 / (n : ℝ) by positivity))
              (show 0 ≤ (h : ℝ) by positivity))
    · have he : good = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha => by
        have := hg a ha
        omega
      rw [he, sum_empty]
      positivity
  rw [sum_sub_distrib] at hv
  rw [add_div]
  linarith

private theorem log_prime_budget {m A : ℕ} (hm : 0 < m) (hA : 0 < A) :
    (((m.primeFactors.filter fun p => A < p).card : ℕ) : ℝ) ≤
      Real.log m / Real.log ((A : ℝ) + 1) := by
  let t := m.primeFactors.filter fun p => A < p
  have hpow : (A+1)^t.card ≤ m := by
    calc
      _ = ∏ _p ∈ t, (A+1) := by simp
      _ ≤ ∏ p ∈ t, p := Finset.prod_le_prod' fun p hp =>
        (mem_filter.mp hp).2
      _ ≤ ∏ p ∈ m.primeFactors, p := by
        apply Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
        exact fun p hp _ => (Nat.mem_primeFactors.mp hp).1.one_le
      _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  have hpow' : ((A : ℝ)+1)^t.card ≤ (m : ℝ) := by exact_mod_cast hpow
  have hl : 0 < Real.log ((A : ℝ)+1) := Real.log_pos (by
    have : (0 : ℝ) < A := by exact_mod_cast hA
    linarith)
  apply (le_div_iff₀ hl).mpr
  have hh := Real.log_le_log (by positivity) hpow'
  simpa only [Real.log_pow] using hh

theorem roughTail_le_log_budget (n A h : ℕ) (hA : 0 < A) (hh : 0 < h) :
    roughTail n A ≤ roughTail (n+h) (A+h) +
      (h : ℝ) / A * (1 + Real.log (n+h : ℕ) / Real.log ((A : ℝ)+1)) := by
  have hl : 0 < Real.log ((A : ℝ)+1) := Real.log_pos (by
    have : (0 : ℝ) < A := by exact_mod_cast hA
    linarith)
  have hc : ((chargePairs n A h).card : ℝ) ≤
      h * (Real.log (n+h : ℕ) / Real.log ((A : ℝ)+1)) := by
    unfold chargePairs
    rw [card_map, card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ _r ∈ Icc 1 h, Real.log (n+h : ℕ) / Real.log ((A : ℝ)+1) := by
        apply sum_le_sum
        intro r hr
        obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
        apply (log_prime_budget (by omega : 0 < n+r) hA).trans
        apply div_le_div_of_nonneg_right _ hl.le
        apply Real.log_le_log
        · exact_mod_cast (show 0 < n+r by omega)
        · exact_mod_cast (show n+r ≤ n+h by omega)
      _ = _ := by simp [Nat.card_Icc]
  refine (roughTail_le_chargePairs n A h hA hh).trans (add_le_add (le_refl _) ?_)
  calc
    _ ≤ ((h : ℝ) + h * (Real.log (n+h : ℕ) / Real.log ((A : ℝ)+1))) / A :=
      div_le_div_of_nonneg_right (add_le_add (le_refl _) hc) (by positivity)
    _ = _ := by ring

theorem roughTail_antitone_cutoff (n : ℕ) : Antitone (roughTail n) := by
  classical
  intro A B hab
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro a ha
  have hh := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hab.trans (mem_Ico.mp hh.1).1,
    (mem_Ico.mp hh.1).2⟩, hh.2⟩

/-- A capped endpoint gives simultaneous bounds on every preceding tail. -/
theorem bounded_endpoint_backward {n A H : ℕ} {B : ℝ} (hA : 0 < A)
    (hend : roughTail n 1 ≤ B) :
    ∀ h ≤ H, h ≤ n → roughTail (n-h) A ≤ B +
      (H : ℝ) / A * (1 + Real.log (n : ℝ) / Real.log ((A : ℝ)+1)) := by
  intro h hH hn
  have hl : 0 < Real.log ((A : ℝ)+1) := Real.log_pos (by
    have : (0 : ℝ) < A := by exact_mod_cast hA
    linarith)
  have hk : 0 ≤ 1 + Real.log (n : ℝ) / Real.log ((A : ℝ)+1) := by
    by_cases hz : n = 0
    · simp [hz]
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hz
      exact add_nonneg (by norm_num) (div_nonneg (Real.log_nonneg hn') hl.le)
  by_cases hz : h = 0
  · subst h
    simp only [Nat.sub_zero]
    exact ((roughTail_antitone_cutoff n hA).trans hend).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) hk))
  · have hh := roughTail_le_log_budget (n-h) A h hA (Nat.pos_of_ne_zero hz)
    rw [Nat.sub_add_cancel hn] at hh
    apply hh.trans
    apply add_le_add
    · exact (roughTail_antitone_cutoff n (show 1 ≤ A+h by omega)).trans hend
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast hH) (by positivity)) hk

/-- The transport sum is exactly the repository's translated rough sum at cutoff one. -/
theorem roughTail_eq_translated (n A : ℕ) (hA : 0 < A) :
    roughTail n A =
      Erdos460.weight n ((Erdos460.roughSet n).filter fun m => A ≤ n-m) := by
  classical
  unfold roughTail Erdos460.weight
  apply sum_bij (fun a _ => n-a)
  · intro a ha
    have hh := mem_filter.mp ha
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hh.1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩,
      by omega⟩
    have he : n - (n - a) = a := by omega
    rw [he]
    exact Or.inr hh.2
  · intro a ha b hb he
    have h₁ := (mem_Ico.mp (mem_filter.mp ha).1).2
    have h₂ := (mem_Ico.mp (mem_filter.mp hb).1).2
    omega
  · intro m hm
    obtain ⟨hm',hc⟩ := mem_filter.mp hm
    obtain ⟨hi,hr⟩ := mem_filter.mp hm'
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    have he : n - (n - m) = m := by omega
    refine ⟨n-m, mem_filter.mpr ⟨mem_Ico.mpr ⟨hc, by omega⟩, ?_⟩, he⟩
    unfold Rough
    rw [he]
    rcases hr with rfl | hp
    · intro p hp hd
      have := Nat.le_of_dvd (by decide : 0 < 1) hd
      have := hp.two_le
      omega
    · exact hp
  · intro a ha
    have h₁ := (mem_Ico.mp (mem_filter.mp ha).1).2
    rw [show n - (n-a) = a by omega]

theorem roughTail_one_eq_forcedWeight (n : ℕ) :
    roughTail n 1 = Erdos460.ProblemSpec.forcedWeight n := by
  classical
  rw [roughTail_eq_translated n 1 (by decide)]
  unfold Erdos460.ProblemSpec.forcedWeight
  congr 1
  apply filter_eq_self.mpr
  intro m hm
  have := (mem_Ico.mp (mem_filter.mp hm).1).2
  omega

theorem forcedWeight_bounded_backward {n A H : ℕ} {B : ℝ} (hA : 0 < A)
    (hend : Erdos460.ProblemSpec.forcedWeight n ≤ B) :
    ∀ h ≤ H, h ≤ n → roughTail (n-h) A ≤ B +
      (H : ℝ) / A * (1 + Real.log (n : ℝ) / Real.log ((A : ℝ)+1)) :=
  bounded_endpoint_backward hA ((roughTail_one_eq_forcedWeight n).le.trans hend)

-- The upper boundary p = a+h is genuinely lost.
example : Rough 5 2 ∧ ¬ Rough (5+1) (2+1) := by
  constructor
  · intro p hp hd
    have h₁ := hp.two_le
    have h₂ := Nat.le_of_dvd (by decide : 0 < 5-2) hd
    interval_cases p
    · exact False.elim ((by decide : ¬ 2 ∣ 5 - 2) hd)
    · decide
  · intro hr
    have := hr 3 (by decide) (by decide)
    omega

#print axioms Erdos460.RoughTransport.divisor_of_lost_offset
#print axioms Erdos460.RoughTransport.transport_dichotomy
#print axioms Erdos460.RoughTransport.card_lost_le_chargePairs
#print axioms Erdos460.RoughTransport.roughTail_le_chargePairs
#print axioms Erdos460.RoughTransport.roughTail_le_log_budget
#print axioms Erdos460.RoughTransport.bounded_endpoint_backward
#print axioms Erdos460.RoughTransport.roughTail_eq_translated
#print axioms Erdos460.RoughTransport.forcedWeight_bounded_backward

end Erdos460.RoughTransport
