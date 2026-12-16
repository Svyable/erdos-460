import FC460Reference
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rough reciprocal mass at consecutive even endpoints

Uses the repository's exact FC definitions with both anchoring conventions.
The even-to-even difference separates surviving reciprocal weight from
odd-prime expirations. Every prescribed drop size occurs at every positive
multiple of a sufficiently large primorial. Neither this result nor the
parity reduction settles pointwise divergence in Erdős #460(iii).
-/

open scoped BigOperators
namespace RoughClock

def Live (b d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ b → d < p

def Expires (b d : ℕ) : Prop := Live b d ∧ (d + 1).Prime ∧ (d + 1) ∣ b

theorem live_next (b d : ℕ) :
    Live b (d + 1) ↔ Live b d ∧ ¬ Expires b d := by
  constructor
  · intro h
    refine ⟨fun p hp hb => by have := h p hp hb; omega, ?_⟩
    rintro ⟨_, hp, hb⟩
    exact (Nat.lt_irrefl _) (h (d + 1) hp hb)
  · rintro ⟨h, he⟩ p hp hb
    have hd := h p hp hb
    by_contra! hn
    have e : p = d + 1 := by omega
    subst p
    exact he ⟨h, hp, hb⟩

noncomputable def term (b i : ℕ) : ℝ := by
  classical exact if Live b (i + 1) then 1 / ((i : ℝ) + 1) else 0

noncomputable def stop (b i : ℕ) : ℝ := by
  classical exact if Expires b (i + 1) then 1 / ((i : ℝ) + 2) else 0

noncomputable def miss (b i : ℕ) : ℝ := by
  classical
  exact if Live b (i + 1) then 0 else 1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)

noncomputable def mass (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, term (n - i) i

theorem clock (b i : ℕ) : term b (i + 1) =
    term b i - (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) + miss b i - stop b i := by
  classical
  simp only [term, miss, stop, live_next b (i + 1)]
  push_cast
  by_cases h : Live b (i + 1) <;> by_cases e : Expires b (i + 1)
  · simp [h, e]
  · simp [h, e]
    ring
  · exact False.elim (h e.1)
  · simp [h, e]

theorem telescope (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2))) =
      1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem expiry_divides_endpoint {n i : ℕ} (hi : i < n)
    (he : Expires (n - i) (i + 1)) : (i + 2).Prime ∧ (i + 2) ∣ n + 2 := by
  refine ⟨he.2.1, ?_⟩
  have h := Nat.dvd_add he.2.2 (dvd_refl (i + 2))
  have e : n - i + (i + 2) = n + 2 := by omega
  rwa [e] at h

theorem balance (n : ℕ) : mass (n + 1) - mass n =
    1 / ((n : ℝ) + 1) + (∑ i ∈ Finset.range n, miss (n - i) i) -
      ∑ i ∈ Finset.range n, stop (n - i) i := by
  classical
  have hnew : Live (n + 1) 1 := fun p hp _ => hp.one_lt
  unfold mass
  rw [Finset.sum_range_succ']
  have h : (∑ i ∈ Finset.range n, term (n + 1 - (i + 1)) (i + 1)) =
    ∑ i ∈ Finset.range n,
      (term (n - i) i - (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) +
        miss (n - i) i - stop (n - i) i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show n + 1 - (i + 1) = n - i by omega, clock]
  rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, telescope]
  have hz : term (n + 1 - 0) 0 = 1 := by simp [term, hnew]
  rw [hz]
  ring

theorem step_of_no_expiry {n : ℕ}
    (hkill : ∀ i < n, ¬ Expires (n - i) (i + 1)) : mass n < mass (n + 1) := by
  classical
  have hs : (∑ i ∈ Finset.range n, stop (n - i) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    unfold stop
    exact if_neg (hkill i hi')
  have hm : 0 ≤ ∑ i ∈ Finset.range n, miss (n - i) i := by
    apply Finset.sum_nonneg
    intro i _
    unfold miss
    split
    · exact le_rfl
    · apply sub_nonneg.mpr
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith [balance n]

theorem prime_step {n : ℕ} (hp : (n + 2).Prime) : mass n < mass (n + 1) := by
  apply step_of_no_expiry
  intro i hi e
  have hd := (expiry_divides_endpoint hi e).2
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

theorem odd_endpoint_no_expiry {n i : ℕ} (hn : n % 2 = 1) (hi : i < n) :
    ¬ Expires (n - i) (i + 1) := by
  intro he
  rcases (expiry_divides_endpoint hi he).1.eq_two_or_odd with h | h
  · have hd := (expiry_divides_endpoint hi he).2
    rw [h] at hd
    omega
  · have hd : 2 ∣ n - i := by omega
    have bad := he.1 2 Nat.prime_two hd
    omega

theorem odd_step {n : ℕ} (hn : n % 2 = 1) : mass n < mass (n + 1) :=
  step_of_no_expiry (fun _ hi => odd_endpoint_no_expiry hn hi)

/-- Pointwise divergence needs to be proved only along even endpoints.
Here `mass n` is the rough sum at endpoint `n + 1`. -/
theorem divergence_even_iff :
    (∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, C < mass n) ↔
      (∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, n % 2 = 1 → C < mass n) := by
  constructor
  · intro h C
    obtain ⟨N, hN⟩ := h C
    exact ⟨N, fun n hn _ => hN n hn⟩
  · intro h C
    obtain ⟨N, hN⟩ := h C
    refine ⟨N + 1, fun n hn => ?_⟩
    by_cases ho : n % 2 = 1
    · exact hN n (by omega) ho
    · have he : (n - 1) % 2 = 1 := by omega
      have hv := (hN (n - 1) (by omega) he).trans (odd_step he)
      rwa [show n - 1 + 1 = n by omega] at hv

theorem live_iff_bounded {b d : ℕ} (hb : 0 < b) :
    Live b d ↔ ∀ p : Fin (b + 1), p.val.Prime → p.val ∣ b → d < p.val := by
  constructor
  · intro h p
    exact h p
  · intro h p hp hd
    exact h ⟨p, by have := Nat.le_of_dvd hb hd; omega⟩ hp hd

theorem live_iff_decide {b d : ℕ} (hb : 0 < b) :
    Live b d ↔ decide (∀ p : Fin (b + 1), p.val.Prime → p.val ∣ b → d < p.val) = true := by
  rw [live_iff_bounded hb, decide_eq_true_eq]

theorem mod_four_falsifier :
    mass 5 < mass 3 ∧ mass 5 < mass 7 := by
  classical
  have h3 : mass 3 = 4 / 3 := by
    unfold mass
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, term]
    norm_num [live_iff_decide, Fin.forall_fin_succ, Nat.not_prime_one, Nat.prime_two, Nat.prime_three, show ¬ Nat.Prime 4 by decide]
  have h5 : mass 5 = 6 / 5 := by
    unfold mass
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, term]
    norm_num [live_iff_decide, Fin.forall_fin_succ, Nat.not_prime_one, Nat.prime_two, Nat.prime_three, show ¬ Nat.Prime 4 by decide]
  have h7 : mass 7 = 31 / 21 := by
    unfold mass
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, term]
    norm_num [live_iff_decide, Fin.forall_fin_succ, Nat.not_prime_one, Nat.prime_two, Nat.prime_three, show ¬ Nat.Prime 4 by decide]
  rw [h3, h5, h7]
  norm_num

#print axioms balance
#print axioms expiry_divides_endpoint
#print axioms prime_step
#print axioms odd_step
#print axioms divergence_even_iff
#print axioms mod_four_falsifier

end RoughClock

open FCReference.Erdos460
open scoped BigOperators

namespace RoughClock

theorem prefix_le {z n t b} (h : b ∈ greedyPrefix z n t) : b ≤ t := by
  classical
  induction t with
  | zero =>
    cases z <;> simp [greedyPrefix] at h ⊢
    exact h
  | succ t ih =>
    simp only [greedyPrefix] at h
    split at h
    · rcases Finset.mem_insert.mp h with rfl | hb
      · exact le_rfl
      · exact (ih hb).trans (Nat.le_succ _)
    · exact (ih h).trans (Nat.le_succ _)

theorem rough_selected {z n a} (ha : 0 < a) (hn : a < n) (h : Rough n a) :
    a ∈ selected z n := by
  classical
  have main (t : ℕ) (ht : a ≤ t) : a ∈ greedyPrefix z n t := by
    induction t with
    | zero => omega
    | succ t ih =>
      simp only [greedyPrefix]
      by_cases hle : a ≤ t
      · have hmem := ih hle
        split
        · exact Finset.mem_insert_of_mem hmem
        · exact hmem
      · have he : t + 1 = a := by omega
        rw [if_pos (Or.inr ?_)]
        · exact Finset.mem_insert.mpr (Or.inl he.symm)
        · intro b hb
          have hb' := prefix_le hb
          rw [he]
          by_contra hc
          obtain ⟨p, hp, hp₁, hp₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
          have hd := Nat.dvd_sub hp₂ hp₁
          have eq : n - b - (n - a) = a - b := by omega
          rw [eq] at hd
          exact h ⟨p, hp, (Nat.le_of_dvd (by omega) hd).trans (Nat.sub_le _ _), hp₁⟩
  exact Finset.mem_filter.mpr ⟨main (n - 1) (by omega), ha, hn⟩

theorem mass_eq (z : Bool) (n : ℕ) : mass n = roughSum z (n + 1) := by
  classical
  unfold mass roughSum term
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun i _ => i + 1)
  · intro i hi
    obtain ⟨hr, hl⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hr
    have eq : n + 1 - (i + 1) = n - i := by omega
    have hr' : Rough (n + 1) (i + 1) := by
      rintro ⟨p, hp, hpi, hpd⟩
      rw [eq] at hpd
      exact (not_lt_of_ge hpi) (hl p hp hpd)
    exact Finset.mem_filter.mpr ⟨rough_selected (by omega) (by omega) hr', hr'⟩
  · intro a _ b _ h
    omega
  · intro a ha
    have parts := Finset.mem_filter.mp ha
    have hb := (Finset.mem_filter.mp parts.1).2
    refine ⟨a - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    intro p hp hd
    by_contra! hn
    have eq : n - (a - 1) = n + 1 - a := by omega
    exact parts.2 ⟨p, hp, by omega, eq ▸ hd⟩
  · intro i hi
    simp only [Nat.cast_add, Nat.cast_one]

theorem actual_odd_step (z : Bool) {n : ℕ} (hn : n % 2 = 1) :
    roughSum z (n + 1) < roughSum z (n + 2) := by
  simpa only [mass_eq z n, mass_eq z (n + 1)] using odd_step hn

theorem actual_divergence_even_iff (z : Bool) :
    (∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, C < roughSum z n) ↔
      (∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, n % 2 = 0 → C < roughSum z n) := by
  constructor
  · intro h C
    obtain ⟨N, hN⟩ := h C
    exact ⟨N, fun n hn _ => hN n hn⟩
  · intro h C
    obtain ⟨N, hN⟩ := h C
    refine ⟨N + 2, fun n hn => ?_⟩
    by_cases he : n % 2 = 0
    · exact hN n (by omega) he
    · have hs : (n - 2) % 2 = 1 := by omega
      have hprev : C < roughSum z (n - 2 + 1) := hN _ (by omega) (by omega)
      have hnow := hprev.trans (actual_odd_step z hs)
      rwa [show n - 2 + 2 = n by omega] at hnow

theorem actual_mod_four_falsifier (z : Bool) :
    roughSum z 6 < roughSum z 4 ∧ roughSum z 6 < roughSum z 8 := by
  simpa only [mass_eq z 5, mass_eq z 3, mass_eq z 7] using mod_four_falsifier

#print axioms mass_eq
#print axioms actual_odd_step
#print axioms actual_divergence_even_iff
#print axioms actual_mod_four_falsifier

end RoughClock

open scoped BigOperators
open FCReference.Erdos460
namespace RoughClock

/-- At even endpoints only odd offsets can be rough. -/
noncomputable def evenMass (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, term (2 * (k - i) - 1) (2 * i)

theorem even_eq (k : ℕ) : evenMass k = mass (2 * k - 1) := by
  classical
  unfold evenMass mass term
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_bij (fun i _ => 2 * i)
  · intro i hi
    obtain ⟨hr, hl⟩ := Finset.mem_filter.mp hi
    have h := Finset.mem_range.mp hr
    have he : 2 * k - 1 - 2 * i = 2 * (k - i) - 1 := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), he ▸ hl⟩
  · intro i _ j _ he
    omega
  · intro j hj
    obtain ⟨hr, hl⟩ := Finset.mem_filter.mp hj
    have h := Finset.mem_range.mp hr
    have hj0 : j % 2 = 0 := by
      by_contra! hn
      exact (show ¬ j + 1 < 2 by omega) (hl 2 Nat.prime_two (by omega))
    have e : 2 * (j / 2) = j := by omega
    have hf : 2 * (k - j / 2) - 1 = 2 * k - 1 - j := by omega
    refine ⟨j / 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, e⟩
    rw [e, hf]
    exact hl
  · intro _ _
    rfl

theorem even_actual (z : Bool) {k : ℕ} (hk : 0 < k) :
    evenMass k = roughSum z (2 * k) := by
  rw [even_eq, mass_eq z, show 2 * k - 1 + 1 = 2 * k by omega]

noncomputable def oddGap (i : ℕ) : ℝ :=
  1 / ((2 * i : ℕ) + 1 : ℝ) - 1 / ((2 * i : ℕ) + 3 : ℝ)

noncomputable def oddMiss (b i : ℕ) : ℝ := by
  classical exact if Live b (2 * i + 1) then 0 else oddGap i

noncomputable def oddStop (b i : ℕ) : ℝ := by
  classical
  exact if Expires b (2 * i + 2) then 1 / ((2 * i : ℕ) + 3 : ℝ) else 0

theorem clock_two {b : ℕ} (hb : b % 2 = 1) (i : ℕ) :
    term b (2 * (i + 1)) = term b (2 * i) - oddGap i + oddMiss b i - oddStop b i := by
  classical
  have hno : ¬ Expires b (2 * i + 1) := by
    intro he
    obtain ⟨j, hj⟩ := he.2.2
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, Nat.mul_assoc] at hj
    omega
  have hlive : Live b (2 * i + 2) ↔ Live b (2 * i + 1) := by
    simpa [hno] using live_next b (2 * i + 1)
  have hlive' : Live b (2 * (i + 1) + 1) ↔
      Live b (2 * i + 1) ∧ ¬ Expires b (2 * i + 2) := by
    simpa [hlive, show 2 * (i + 1) + 1 = (2 * i + 2) + 1 by omega] using
      live_next b (2 * i + 2)
  simp only [term, oddGap, oddMiss, oddStop, hlive']
  push_cast
  by_cases h : Live b (2 * i + 1) <;> by_cases e : Expires b (2 * i + 2)
  · simp [h, e]
  · simp [h, e]
    ring
  · exact False.elim (h (hlive.mp e.1))
  · simp [h, e]

theorem telescope_odd (k : ℕ) :
    (∑ i ∈ Finset.range k, oddGap i) = 1 - 1 / ((2 * k : ℕ) + 1 : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold oddGap
    push_cast
    ring

theorem even_balance (k : ℕ) :
    evenMass (k + 1) - evenMass k =
      1 / ((2 * k : ℕ) + 1 : ℝ) + (∑ i ∈ Finset.range k, oddMiss (2 * (k - i) - 1) i) -
          ∑ i ∈ Finset.range k, oddStop (2 * (k - i) - 1) i := by
  classical
  unfold evenMass
  rw [Finset.sum_range_succ']
  have h : (∑ i ∈ Finset.range k, term (2 * (k + 1 - (i + 1)) - 1) (2 * (i + 1))) =
    ∑ i ∈ Finset.range k, (term (2 * (k - i) - 1) (2 * i) - oddGap i +
      oddMiss (2 * (k - i) - 1) i - oddStop (2 * (k - i) - 1) i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hb := Finset.mem_range.mp hi
    rw [show k + 1 - (i + 1) = k - i by omega, clock_two (by omega)]
  rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, telescope_odd]
  have hfirst (b : ℕ) : term b (2 * 0) = 1 := by
    have hl : Live b 1 := fun p hp _ => hp.one_lt
    simp [term, hl]
  rw [hfirst]
  ring

/-- At endpoint `(q+1)*p` the offset that could disappear costs exactly `1/p`.
The test takes place at the quotient `q`, not at the original endpoint. -/
theorem expiry_quotient {p q : ℕ} (hp : p.Prime) :
    Expires (p * q) (p - 1) ↔ Live q (p - 1) := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have e : p - 1 + 1 = p := by omega
  unfold Expires
  rw [e]
  constructor
  · rintro ⟨h, _, _⟩ r hr hd
    exact h r hr (dvd_mul_of_dvd_right hd _)
  · intro h
    refine ⟨?_, hp, dvd_mul_right p q⟩
    intro r hr hd
    rcases hr.dvd_mul.mp hd with hdiv | hdiv
    · have he := (Nat.dvd_prime hp).mp hdiv
      rcases he with he | he
      · have := hr.one_lt
        omega
      · omega
    · exact h r hr hdiv

theorem oddGap_nonneg (i : ℕ) : 0 ≤ oddGap i := by
  unfold oddGap
  apply sub_nonneg.mpr
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem odd_expiry_needed_for_drop {k : ℕ} (h : evenMass (k+1) < evenMass k) :
    ∃ i < k, Expires (2 * (k - i) - 1) (2 * i + 2) := by
  classical
  by_contra! hno
  have h0 : (∑ i ∈ Finset.range k, oddStop (2 * (k - i) - 1) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact if_neg (hno i (Finset.mem_range.mp hi))
  have hm : 0 ≤ ∑ i ∈ Finset.range k, oddMiss (2 * (k - i) - 1) i := by
    apply Finset.sum_nonneg
    intro i _
    unfold oddMiss
    split
    · exact le_rfl
    · exact oddGap_nonneg i
  have hpos : 0 < 1 / ((2 * k : ℕ) + 1 : ℝ) := by positivity
  linarith [even_balance k]

/-- Every odd-prime loss is at a proper prime divisor of the new even endpoint.
If its square exceeds the endpoint, the endpoint must be twice that prime. -/
theorem expiry_shape {k i : ℕ} (hi : i < k)
    (he : Expires (2 * (k - i) - 1) (2 * i + 2)) :
    (2 * i + 3).Prime ∧ (2 * i + 3) ∣ 2 * (k + 1) ∧
      (2 * i + 3) * (2 * i + 3) ≤ 2 * (k + 1) ∨
    (2 * i + 3).Prime ∧ 2 * (k + 1) = 2 * (2 * i + 3) := by
  let p := 2 * i + 3
  have hp : p.Prime := he.2.1
  obtain ⟨q, hq⟩ := he.2.2
  change 2 * (k - i) - 1 = p * q at hq
  have hq0 : 0 < q := by
    by_contra! hn
    have hqz : q = 0 := by omega
    rw [hqz, Nat.mul_zero] at hq
    omega
  have hm : 2 * (k + 1) = p * (q + 1) := by
    rw [Nat.mul_succ p q, ← hq]
    dsimp [p]
    omega
  by_cases hq1 : q = 1
  · right
    exact ⟨hp, by rw [hm, hq1]; omega⟩
  · left
    refine ⟨hp, ⟨q + 1, hm⟩, ?_⟩
    have e : p - 1 = 2 * i + 2 := by dsimp [p]
    have hl : Live q (p - 1) := (expiry_quotient hp).mp (by rw [e, ← hq]; exact he)
    have hq2 : q ≠ 1 := hq1
    have hd := Nat.minFac_dvd q
    have hh := hl _ (Nat.minFac_prime hq2) hd
    have hb := Nat.le_of_dvd hq0 hd
    rw [hm]
    exact Nat.mul_le_mul_left p (by omega)

theorem actual_drop_prime (z : Bool) {k : ℕ} (hk : 0 < k)
    (h : roughSum z (2 * (k + 1)) < roughSum z (2 * k)) :
    ∃ p : ℕ, p.Prime ∧ p % 2 = 1 ∧ p ∣ 2 * (k + 1) ∧
      (p * p ≤ 2 * (k + 1) ∨ 2 * (k + 1) = 2 * p) := by
  rw [← even_actual z (by omega : 0 < k + 1), ← even_actual z hk] at h
  obtain ⟨i, hi, he⟩ := odd_expiry_needed_for_drop h
  refine ⟨2 * i + 3, he.2.1, by omega, ?_⟩
  rcases expiry_shape hi he with ⟨_, hd, hs⟩ | ⟨_, hs⟩
  · exact ⟨hd, Or.inl hs⟩
  · exact ⟨⟨2, by omega⟩, Or.inr hs⟩

theorem miss_lower {k : ℕ} (hk : 4 ≤ k) :
    (2 : ℝ) / 63 ≤ ∑ i ∈ Finset.range k, oddMiss (2 * (k-i) - 1) i := by
  classical
  have pick : ∃ i : ℕ, (i = 1 ∨ i = 2 ∨ i = 3) ∧
      3 ∣ 2 * (k - i) - 1 := by
    by_cases h : k % 3 = 0
    · exact ⟨1, Or.inl rfl, by omega⟩
    · by_cases h' : k % 3 = 1
      · exact ⟨2, Or.inr (Or.inl rfl), by omega⟩
      · exact ⟨3, Or.inr (Or.inr rfl), by omega⟩
  obtain ⟨i, hi, hd⟩ := pick
  have hno : ¬ Live (2 * (k - i) - 1) (2 * i + 1) := by
    intro h
    have := h 3 Nat.prime_three hd
    omega
  have hterm : (2 : ℝ) / 63 ≤ oddMiss (2 * (k-i) - 1) i := by
    unfold oddMiss
    rw [if_neg hno]
    rcases hi with rfl | rfl | rfl <;> norm_num [oddGap]
  refine hterm.trans (Finset.single_le_sum (f := fun j => oddMiss (2 * (k-j) - 1) j)
    (fun j _ => ?_) (Finset.mem_range.mpr (by omega)))
  unfold oddMiss
  split
  · exact le_rfl
  · exact oddGap_nonneg j

theorem drop_requires_budget {k : ℕ} (hk : 4 ≤ k)
    (h : evenMass (k+1) < evenMass k) :
    (2 : ℝ) / 63 < ∑ i ∈ Finset.range k, oddStop (2 * (k-i) - 1) i := by
  have hpos : 0 < 1 / ((2 * k : ℕ) + 1 : ℝ) := by positivity
  linarith [even_balance k, miss_lower hk]

#print axioms even_actual
#print axioms even_balance
#print axioms expiry_quotient
#print axioms expiry_shape
#print axioms actual_drop_prime
#print axioms drop_requires_budget

end RoughClock

open scoped BigOperators
open FCReference.Erdos460
namespace RoughClock

/-- The gain excluding expiration lies between zero and one. -/
theorem even_gains_le_one (k : ℕ) :
    1 / ((2 * k : ℕ) + 1 : ℝ) +
      (∑ i ∈ Finset.range k, oddMiss (2 * (k-i) - 1) i) ≤ 1 := by
  have h : (∑ i ∈ Finset.range k, oddMiss (2 * (k-i) - 1) i) ≤
      ∑ i ∈ Finset.range k, oddGap i := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hL : Live (2 * (k-i) - 1) (2 * i + 1)
    · simpa [oddMiss, hL] using oddGap_nonneg i
    · simp [oddMiss, hL]
  rw [telescope_odd] at h
  linarith

theorem all_small_prime_drops (k y : ℕ)
    (hall : ∀ p ≤ y, Nat.Prime p → p ∣ 2 * (k + 1)) :
    (∑ p ∈ (Finset.range (y + 1)).filter (fun p => Nat.Prime p ∧ 2 < p),
        1 / (p : ℝ)) - 1 ≤ evenMass k - evenMass (k + 1) := by
  classical
  let primes := (Finset.range (y + 1)).filter (fun p => Nat.Prime p ∧ 2 < p)
  let f : ℕ → ℕ := fun p => (p - 3) / 2
  let wt := fun i => oddStop (2 * (k - i) - 1) i
  have hp_info (p : ℕ) (hp : p ∈ primes) :
      2 * f p + 3 = p ∧ f p < k ∧ Expires (2 * (k - f p) - 1) (2 * f p + 2) := by
    obtain ⟨hpy, hpr, hp2⟩ := Finset.mem_filter.mp hp
    have hpy' := Finset.mem_range.mp hpy
    have hodd := hpr.eq_two_or_odd.resolve_left (by omega)
    have hd := hall p (by omega) hpr
    have hp_le := Nat.le_of_dvd (by omega : 0 < 2 * (k + 1)) hd
    have hh : 2 * f p + 3 = p := by dsimp [f]; omega
    have hi : f p < k := by omega
    have hp_sub : 2 * (k - f p) - 1 = 2 * (k + 1) - p := by omega
    refine ⟨hh, hi, ?_⟩
    refine ⟨?_, by rw [show 2 * f p + 2 + 1 = p by omega]; exact hpr, ?_⟩
    · intro r hr hrd
      by_contra! hle
      have hm := hall r (by omega) hr
      have hrp : r ∣ p := by
        have H := Nat.dvd_sub hm hrd
        rwa [show 2 * (k + 1) - (2 * (k - f p) - 1) = p by omega] at H
      rcases (Nat.dvd_prime hpr).mp hrp with he | he
      · have := hr.one_lt
        omega
      · omega
    · rw [hp_sub, show 2 * f p + 2 + 1 = p by omega]
      exact Nat.dvd_sub hd (dvd_refl p)
  have hsub : primes.image f ⊆ Finset.range k := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (hp_info p hp).2.1
  have hinj : Set.InjOn f ↑primes := by
    intro a ha b hb he
    have h1 := (hp_info a ha).1
    have h2 := (hp_info b hb).1
    omega
  have hs : (∑ p ∈ primes, 1 / (p : ℝ)) = ∑ i ∈ primes.image f, wt i := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro p hp
    have ⟨he, _, hh⟩ := hp_info p hp
    dsimp [wt, oddStop]
    rw [if_pos hh]
    simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun d : ℕ => (1 : ℝ) / (d : ℝ)) he.symm
  have hle : (∑ i ∈ primes.image f, wt i) ≤ ∑ i ∈ Finset.range k, wt i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro i _ _
    unfold wt oddStop
    split
    · positivity
    · exact le_rfl
  change (∑ p ∈ primes, 1 / (p : ℝ)) - 1 ≤ _
  rw [hs]
  linarith [even_balance k, even_gains_le_one k]

theorem primorial_multiple_jump (z : Bool) {y m : ℕ} (hy : 3 ≤ y) (hm : 0 < m)
    (hd : primorial y ∣ m) :
    (∑ p ∈ (Finset.range (y + 1)).filter (fun p => Nat.Prime p ∧ 2 < p),
        1 / (p : ℝ)) - 1 ≤ roughSum z (m - 2) - roughSum z m := by
  have h6 : 6 ≤ m := ((show 6 ≤ primorial 3 by decide).trans (primorial_mono hy)).trans
    (Nat.le_of_dvd hm hd)
  have h2 := (Nat.prime_two.dvd_primorial_iff.mpr (show 2 ≤ y by omega)).trans hd
  obtain ⟨s, hs⟩ := h2
  let k := s - 1
  have hk : 0 < k := by dsimp [k]; omega
  have he : 2 * (k + 1) = m := by dsimp [k]; omega
  have hp : 2 * k = m - 2 := by omega
  have h := all_small_prime_drops k y (fun p hpy hpr => he.symm ▸
    ((hpr.dvd_primorial_iff.mpr hpy).trans hd))
  rwa [even_actual z hk, even_actual z (by omega : 0 < k+1), he, hp] at h

theorem primorial_jump (z : Bool) {y : ℕ} (hy : 3 ≤ y) :
    (∑ p ∈ (Finset.range (y + 1)).filter (fun p => Nat.Prime p ∧ 2 < p),
        1 / (p : ℝ)) - 1 ≤ roughSum z (primorial y - 2) - roughSum z (primorial y) :=
  primorial_multiple_jump z hy (primorial_pos _) (dvd_refl _)

theorem unbounded_odd_prime_budget (C : ℝ) (Y : ℕ) :
    ∃ y ≥ Y, C < (∑ p ∈ (Finset.range (y + 1)).filter (fun p => Nat.Prime p ∧ 2 < p),
        1 / (p : ℝ)) - 1 := by
  classical
  by_contra! h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c := C + 4)
  · intro p
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · intro n
    let y := max Y n
    have hyY : Y ≤ y := by dsimp [y]; omega
    have hs := h y hyY
    have hdom : Finset.range n ⊆ Finset.range (y+1) := by
      intro p hp
      have := Finset.mem_range.mp hp
      apply Finset.mem_range.mpr
      dsimp [y]
      omega
    have hexp : (∑ p ∈ Finset.range (y+1),
      Set.indicator {p : ℕ | p.Prime} (fun p => (1 : ℝ) / p) p) ≤
        (∑ p ∈ (Finset.range (y + 1)).filter (fun p => Nat.Prime p ∧ 2 < p),
          (1 : ℝ) / p) + 3 := by
      have hh : (∑ p ∈ Finset.range (y+1),
          ((if Nat.Prime p ∧ 2 < p then (1 : ℝ) / p else 0) +
            (if p < 3 then 1 else 0))) =
          (∑ p ∈ (Finset.range (y + 1)).filter (fun p => Nat.Prime p ∧ 2 < p),
            (1 : ℝ) / p) +
          ∑ p ∈ (Finset.range (y+1)).filter (fun p => p < 3), (1 : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
      have hcard : (((Finset.range (y+1)).filter (fun p => p < 3)).card : ℝ) ≤ 3 := by
        exact_mod_cast (Finset.card_le_card (t := Finset.range 3)
          (fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2))
      have hl : (∑ p ∈ Finset.range (y+1),
          Set.indicator {p : ℕ | p.Prime} (fun p => (1 : ℝ) / p) p) ≤
          (∑ p ∈ (Finset.range (y + 1)).filter (fun p => Nat.Prime p ∧ 2 < p),
            (1 : ℝ) / p) + ∑ p ∈ (Finset.range (y+1)).filter (fun p => p < 3), (1 : ℝ) := by
        calc
          _ ≤ ∑ p ∈ Finset.range (y+1),
              ((if Nat.Prime p ∧ 2 < p then (1 : ℝ) / p else 0) +
                (if p < 3 then 1 else 0)) := by
            apply Finset.sum_le_sum
            intro p _
            by_cases hp : p.Prime
            · have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
              by_cases hlarge : 2 < p
              · have hn : ¬ p < 3 := by omega
                simp [hp, hlarge, hn]
              · have hsmall : p < 3 := by omega
                simp [hp, hlarge, hsmall]
                have hh1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
                simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hh1
            · by_cases hsmall : p < 3 <;>
                simp [hp, hsmall]
          _ = _ := hh
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hl
      linarith
    have htotal := (Finset.sum_le_sum_of_subset_of_nonneg hdom
      (fun p _ _ => Set.indicator_nonneg
        (s := {p : ℕ | p.Prime}) (f := fun p => (1 : ℝ) / p)
        (fun _ _ => by positivity) p)).trans hexp
    linarith

theorem unbounded_primorial_jumps (z : Bool) (C : ℝ) (Y : ℕ) :
    ∃ y ≥ Y, C < roughSum z (primorial y - 2) - roughSum z (primorial y) := by
  obtain ⟨y, hy, hc⟩ := unbounded_odd_prime_budget C (max Y 3)
  exact ⟨y, by omega, hc.trans_le (primorial_jump z (by omega))⟩

/-- Arbitrarily large drops occur on entire arithmetic progressions, not just at
a sequence of isolated exceptional endpoints. -/
theorem progression_of_large_drops (C : ℝ) (Y : ℕ) :
    ∃ y ≥ Y, ∀ (z : Bool) (m : ℕ), 0 < m → primorial y ∣ m →
      C < roughSum z (m - 2) - roughSum z m := by
  obtain ⟨y, hy, hc⟩ := unbounded_odd_prime_budget C (max Y 3)
  exact ⟨y, by omega, fun z m hm hd =>
    hc.trans_le (primorial_multiple_jump z (by omega) hm hd)⟩

#print axioms all_small_prime_drops
#print axioms primorial_jump
#print axioms unbounded_primorial_jumps
#print axioms progression_of_large_drops

end RoughClock
