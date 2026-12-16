import Mathlib

/-! # One-step transport for the rough reciprocal sum of Erdős #460(iii)

Instead of resieving the whole sum at an adjacent endpoint, transport each mark
along the diagonal on which its translate is unchanged.
-/
namespace RoughDrop460
open Finset

def survives (m a : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → a < p

noncomputable def mark (n i : ℕ) : ℝ := by
  classical
  exact if survives (n - (i + 1)) (i + 1) then 1 else 0

noncomputable def weight (i : ℕ) : ℝ := ((i : ℝ) + 1)⁻¹

noncomputable def mass (n : ℕ) : ℝ := ∑ i ∈ range (n - 1), mark n i * weight i

noncomputable def aging (n : ℕ) : ℝ :=
  ∑ i ∈ range (n - 1), mark n i * (weight i - weight (i + 1))

noncomputable def death (n i : ℕ) : ℝ := by
  classical
  exact if (i + 2).Prime ∧ (i + 2) ∣ n - (i + 1) ∧
    survives (n - (i + 1)) (i + 1) then 1 else 0

noncomputable def hazard (n : ℕ) : ℝ :=
  ∑ i ∈ range (n - 1), death n i * weight (i + 1)

theorem mark_shift (n i : ℕ) :
    mark n i - mark (n + 1) (i + 1) = death n i := by
  classical
  have he : n + 1 - (i + 1 + 1) = n - (i + 1) := by omega
  unfold mark death
  rw [he]
  by_cases hold : survives (n - (i + 1)) (i + 1)
  · by_cases hp : (i + 2).Prime ∧ (i + 2) ∣ n - (i + 1)
    · have hn : ¬ survives (n - (i + 1)) (i + 1 + 1) := by
        intro hs
        have := hs _ hp.1 hp.2
        omega
      simp [hold, hp, hn]
    · have hn : survives (n - (i + 1)) (i + 1 + 1) := by
        intro p hprime hd
        have hlt := hold p hprime hd
        by_contra h
        have eq : p = i + 2 := by omega
        exact hp ⟨eq ▸ hprime, eq ▸ hd⟩
      simp [hold, hp, hn]
  · have hn : ¬ survives (n - (i + 1)) (i + 1 + 1) := by
      intro hs
      exact hold fun p hp hd => Nat.lt_of_le_of_lt (by omega) (hs p hp hd)
    simp [hold, hn]

theorem death_on_divisor (n i : ℕ) (hi : i < n - 1)
    (h : death n i ≠ 0) : (i+2).Prime ∧ (i+2) ∣ n+1 := by
  classical
  have he : (i+2).Prime ∧ (i+2) ∣ n-(i+1) ∧
      survives (n-(i+1)) (i+1) := by
    by_contra hh
    exact h (if_neg hh)
  have ep : n + 1 = (n - (i + 1)) + (i + 2) := by omega
  exact ⟨he.1, ep ▸ Nat.dvd_add he.2.1 (dvd_refl _)⟩

theorem mark_one (n : ℕ) : mark n 0 = 1 := by
  classical
  apply if_pos
  intro p hp _
  exact hp.one_lt

/-- Aging and losses paid at divisors are the only sources of a drop. -/
theorem mass_drop (n : ℕ) (hn : 1 ≤ n) :
    mass n - mass (n + 1) = aging n + hazard n - 1 := by
  have hn' : n + 1 - 1 = (n - 1) + 1 := by omega
  have hz : weight 0 = 1 := by simp [weight]
  have hsum :
      (∑ i ∈ range (n-1),
        (mark n i * weight i - mark (n+1) (i+1) * weight (i+1))) =
      ∑ i ∈ range (n-1),
        (mark n i * (weight i - weight (i+1)) + death n i * weight (i+1)) := by
    apply sum_congr rfl
    intro i _
    linear_combination weight (i+1) * mark_shift n i
  unfold mass aging hazard
  rw [hn', sum_range_succ', mark_one, hz, one_mul]
  rw [← sum_add_distrib, ← hsum, sum_sub_distrib]
  ring

theorem death_at_small_divisor (n i : ℕ) (hi : i < n - 1)
    (hp : (i+2).Prime) (hdiv : ∀ q, q.Prime → q ≤ i+2 → q ∣ n+1) :
    death n i = 1 := by
  classical
  have he : n - (i+1) = (n+1) - (i+2) := by omega
  apply if_pos
  refine ⟨hp, he ▸ Nat.dvd_sub (hdiv _ hp le_rfl) (dvd_refl _), ?_⟩
  intro q hq hd
  by_contra! hle
  have hqdiv := hdiv q hq (by omega)
  have e : (n+1) - (n-(i+1)) = i+2 := by omega
  have h := Nat.dvd_sub hqdiv hd
  rw [e] at h
  have hqeq := (Nat.dvd_prime hp).mp h
  rcases hqeq with h1 | h2
  · exact hq.ne_one h1
  · omega

/-- Accounting over a whole interval, not just an isolated record drop. -/
theorem mass_drop_interval (n k : ℕ) (hn : 1 ≤ n) :
    mass n - mass (n + k) =
      ∑ j ∈ range k, (aging (n + j) + hazard (n + j) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [sum_range_succ, Nat.add_succ]
      linarith [mass_drop (n + k) (by omega)]

/-- No old mark expires at a prime endpoint. -/
theorem hazard_eq_zero_of_prime (n : ℕ) (hp : (n + 1).Prime) :
    hazard n = 0 := by
  unfold hazard
  apply sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  have h : death n i = 0 := by
    by_contra hne
    obtain ⟨_, hd⟩ := death_on_divisor n i hi' hne
    rcases (Nat.dvd_prime hp).mp hd with h1 | he <;> omega
  simp [h]

#print axioms mass_drop_interval
#print axioms hazard_eq_zero_of_prime
#print axioms mark_shift
#print axioms death_on_divisor
#print axioms mass_drop
#print axioms death_at_small_divisor
end RoughDrop460
