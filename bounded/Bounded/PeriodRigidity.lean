import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Erdős 460(iii), bounded direction: period rigidity of the small-prime sieve

Fix a finite set `S` of primes, with product `M`, and one residue `r p` for each `p ∈ S`
(think: the residues of `n` modulo the primes up to `z`). An offset `a` *avoids* `r` if
`a % p ≠ r p % p` for every `p ∈ S`.

* `card_avoids_window`: every window of `M` consecutive integers contains exactly
  `∏ p ∈ S, (p - 1)` avoiders, whatever the residues are.
* `weighted_lower` / `weighted_upper`: for a nonnegative antitone weight `w`, the weighted
  avoider sum over `k` whole periods is squeezed between `(C/M)` times the weight of the
  same stretch shifted by one period in either direction (`C = ∏ (p - 1)`).
* `residue_choice_gain_le`: hence two residue choices change the weighted sum over
  `[x, x + kM)` by at most `(C/M) * ∑_{x-M ≤ a < x+M} w a`.

So a residue choice for `n` modulo the primes in `S` can only move weight within about one
period. This is the elementary half of the obstruction recorded in `README.md`.
-/

namespace Erdos460Bounded

open Finset

/-- `a` avoids the residue `r p` modulo every `p ∈ S`. -/
def Avoids (S : Finset ℕ) (r : ℕ → ℕ) (a : ℕ) : Prop := ∀ p ∈ S, a % p ≠ r p % p

instance (S : Finset ℕ) (r : ℕ → ℕ) (a : ℕ) : Decidable (Avoids S r a) := by
  unfold Avoids; infer_instance

/-- The indicator of `Avoids`, as a natural number. -/
def ind (S : Finset ℕ) (r : ℕ → ℕ) (a : ℕ) : ℕ := if Avoids S r a then 1 else 0

lemma avoids_mod (S : Finset ℕ) (r : ℕ → ℕ) (a : ℕ) :
    Avoids S r a ↔ Avoids S r (a % ∏ p ∈ S, p) := by
  unfold Avoids
  refine forall₂_congr fun p hp => ?_
  rw [Nat.mod_mod_of_dvd _ (Finset.dvd_prod_of_mem _ hp)]

lemma avoids_add_mul (S : Finset ℕ) (r : ℕ → ℕ) (a k : ℕ) :
    Avoids S r (a + k * ∏ p ∈ S, p) ↔ Avoids S r a := by
  rw [avoids_mod S r (a + _), avoids_mod S r a, Nat.add_mul_mod_self_right]

/-- Splitting a sum over `range (k * M)` into `k` consecutive blocks of length `M`. -/
lemma sum_range_mul_blocks {β : Type*} [AddCommMonoid β] (f : ℕ → β) (M : ℕ) :
    ∀ k : ℕ, ∑ c ∈ range (k * M), f c = ∑ q ∈ range k, ∑ s ∈ range M, f (q * M + s)
  | 0 => by simp
  | k + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul_blocks f M k, Finset.sum_range_succ]

/-- If `M` is coprime to `p > 0`, then exactly one `q < p` has `(q * M + s) % p = t`,
for each `t < p`. -/
lemma card_filter_affine_mod_eq (p M s t : ℕ) (hp : 0 < p) (hcop : Nat.Coprime M p)
    (ht : t < p) : ((range p).filter fun q => (q * M + s) % p = t).card = 1 := by
  set f : ℕ → ℕ := fun q => (q * M + s) % p
  have hinj : Set.InjOn f (range p) := by
    intro q₁ h₁ q₂ h₂ h
    simp only [coe_range, Set.mem_Iio] at h₁ h₂
    have h' : q₁ * M + s ≡ q₂ * M + s [MOD p] := h
    have h'' : q₁ * M ≡ q₂ * M [MOD p] := Nat.ModEq.add_right_cancel' s h'
    have h3 : q₁ ≡ q₂ [MOD p] :=
      Nat.ModEq.cancel_right_of_coprime (by rw [Nat.gcd_comm]; exact hcop) h''
    unfold Nat.ModEq at h3
    rwa [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at h3
  have himage : (range p).image f = range p := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
    · rw [Finset.card_image_of_injOn hinj]
  have htmem : t ∈ (range p).image f := by rw [himage]; exact Finset.mem_range.mpr ht
  obtain ⟨q₀, hq₀, hfq₀⟩ := Finset.mem_image.mp htmem
  rw [Finset.card_eq_one]
  refine ⟨q₀, ?_⟩
  ext q
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hfq⟩
    exact hinj (by simpa using hq) (by simpa using hq₀) (hfq.trans hfq₀.symm)
  · rintro rfl
    exact ⟨hq₀, hfq₀⟩

/-- Exactly `∏ (p - 1)` residues modulo `M = ∏ p` avoid the chosen classes. -/
theorem card_avoids_range (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (r : ℕ → ℕ) :
    ((range (∏ p ∈ S, p)).filter (Avoids S r)).card = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Finset.filter_true_of_mem]
    · rfl
    · intro a _ p hp
      exact absurd hp (Finset.notMem_empty p)
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have ih := ih hS'
    set M := ∏ q ∈ S, q with hM
    have hcop : Nat.Coprime M p := by
      apply Nat.Coprime.prod_left
      intro q hq
      exact (Nat.coprime_primes (hS' q hq) hp).2 (fun h => hpS (h ▸ hq))
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS, Finset.card_filter,
      sum_range_mul_blocks _ M p, Finset.sum_comm]
    -- for each residue `s < M`, count the `q < p`
    have key : ∀ s ∈ range M,
        (∑ q ∈ range p, if Avoids (insert p S) r (q * M + s) then 1 else 0) =
          (if Avoids S r s then 1 else 0) * (p - 1) := by
      intro s _
      have hsplit : ∀ q, Avoids (insert p S) r (q * M + s) ↔
          ((q * M + s) % p ≠ r p % p ∧ Avoids S r s) := by
        intro q
        unfold Avoids
        rw [Finset.forall_mem_insert]
        apply and_congr Iff.rfl
        refine forall₂_congr fun q' hq' => ?_
        have hdvd : q' ∣ M := Finset.dvd_prod_of_mem _ hq'
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, mul_zero, Nat.zero_mod,
          zero_add, Nat.mod_mod]
      simp_rw [hsplit]
      by_cases hs : Avoids S r s
      · simp only [hs, and_true, ite_true, one_mul]
        rw [← Finset.card_filter]
        have hcount := card_filter_affine_mod_eq p M s (r p % p) hp.pos hcop
          (Nat.mod_lt _ hp.pos)
        have hsum := Finset.card_filter_add_card_filter_not
          (s := range p) (fun q => (q * M + s) % p = r p % p)
        rw [hcount, Finset.card_range] at hsum
        have hne : ((range p).filter fun q => (q * M + s) % p ≠ r p % p) =
            (range p).filter (fun q => ¬ ((q * M + s) % p = r p % p)) := rfl
        rw [hne]
        omega
      · simp [hs]
    rw [Finset.sum_congr rfl key, ← Finset.sum_mul, ← Finset.card_filter, ih, mul_comm]

/-- A predicate that only sees `a % M` has the same count on every window of length `M`. -/
lemma sum_Ico_periodic (f : ℕ → ℕ) (M : ℕ) (hf : ∀ a, f (a + M) = f a) :
    ∀ x, ∑ a ∈ Ico x (x + M), f a = ∑ a ∈ range M, f a
  | 0 => by rw [Finset.range_eq_Ico, zero_add]
  | x + 1 => by
    have h := sum_Ico_periodic f M hf x
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp
    have e1 : ∑ a ∈ Ico x (x + M + 1), f a = ∑ a ∈ Ico x (x + M), f a + f (x + M) :=
      Finset.sum_Ico_succ_top (by omega) f
    have e2 : ∑ a ∈ Ico x (x + M + 1), f a = f x + ∑ a ∈ Ico (x + 1) (x + M + 1), f a :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) f
    have e3 : x + 1 + M = x + M + 1 := by omega
    rw [e3]
    have := hf x
    omega

/-- **Period rigidity.** Every window of `M = ∏ p` consecutive integers contains exactly
`∏ (p - 1)` integers avoiding the chosen classes, for every choice of classes. -/
theorem card_avoids_window (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (r : ℕ → ℕ) (x : ℕ) :
    ((Ico x (x + ∏ p ∈ S, p)).filter (Avoids S r)).card = ∏ p ∈ S, (p - 1) := by
  rw [Finset.card_filter, sum_Ico_periodic, ← Finset.card_filter, card_avoids_range S hS r]
  intro a
  have h := avoids_add_mul S r a 1
  rw [one_mul] at h
  by_cases ha : Avoids S r a
  · simp only [ha, h.mpr ha, ite_true]
  · have ha' : ¬ Avoids S r (a + ∏ p ∈ S, p) := fun h' => ha (h.mp h')
    simp only [ha, ha', ite_false]

section weighted

variable (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (r : ℕ → ℕ) (w : ℕ → ℝ)

/-- Weighted avoider sum over a block. -/
noncomputable def wsum (s : Finset ℕ) : ℝ := ∑ a ∈ s, if Avoids S r a then w a else 0

include hS in
/-- One block, bounded below by its right endpoint's weight. -/
lemma block_lower (hw : Antitone w) (y : ℕ) :
    ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) * w (y + ∏ p ∈ S, p) ≤
      wsum S r w (Ico y (y + ∏ p ∈ S, p)) := by
  unfold wsum
  rw [← Finset.sum_filter, ← card_avoids_window S hS r y]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_Ico] at ha
  exact hw (by omega)

include hS in
/-- One block, bounded above by its left endpoint's weight. -/
lemma block_upper (hw : Antitone w) (y : ℕ) :
    wsum S r w (Ico y (y + ∏ p ∈ S, p)) ≤
      ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) * w y := by
  unfold wsum
  rw [← Finset.sum_filter, ← card_avoids_window S hS r y]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_Ico] at ha
  exact hw (by omega)

/-- A full block of an antitone weight is at most `M` times its left endpoint value. -/
lemma block_total_le (hw : Antitone w) (y M : ℕ) :
    ∑ a ∈ Ico y (y + M), w a ≤ (M : ℝ) * w y := by
  calc ∑ a ∈ Ico y (y + M), w a ≤ ∑ _a ∈ Ico y (y + M), w y := by
        apply Finset.sum_le_sum; intro a ha; simp only [Finset.mem_Ico] at ha; exact hw ha.1
    _ = (M : ℝ) * w y := by simp

/-- A full block of an antitone weight is at least `M` times its right endpoint value. -/
lemma block_total_ge (hw : Antitone w) (y M : ℕ) :
    (M : ℝ) * w (y + M) ≤ ∑ a ∈ Ico y (y + M), w a := by
  calc (M : ℝ) * w (y + M) = ∑ _a ∈ Ico y (y + M), w (y + M) := by simp
    _ ≤ ∑ a ∈ Ico y (y + M), w a := by
        apply Finset.sum_le_sum; intro a ha; simp only [Finset.mem_Ico] at ha
        exact hw (by omega)

lemma wsum_Ico_split (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z) :
    wsum S r w (Ico x z) = wsum S r w (Ico x y) + wsum S r w (Ico y z) := by
  unfold wsum; rw [Finset.sum_Ico_consecutive _ hxy hyz]

include hS in
/-- **Lower squeeze.** Over `k` whole periods, the weighted avoider sum is at least
`C/M` times the weight of the stretch shifted one period to the right. -/
theorem weighted_lower (hw : Antitone w) (x : ℕ) :
    ∀ k : ℕ,
      ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) / (∏ p ∈ S, p : ℕ) *
          ∑ a ∈ Ico (x + ∏ p ∈ S, p) (x + (k + 1) * ∏ p ∈ S, p), w a ≤
        wsum S r w (Ico x (x + k * ∏ p ∈ S, p))
  | 0 => by simp [wsum]
  | k + 1 => by
    have ih := weighted_lower hw x k
    have hb := block_lower S hS r w hw (x + k * ∏ p ∈ S, p)
    set M := ∏ p ∈ S, p with hM
    set C := ∏ p ∈ S, (p - 1) with hC
    have hMpos : 0 < M := Finset.prod_pos fun p hp => (hS p hp).pos
    have ht := block_total_le w hw (x + (k + 1) * M) M
    have e1 : x + k * M + M = x + (k + 1) * M := by ring
    rw [e1] at hb
    have hs1 : ∑ a ∈ Ico (x + M) (x + (k + 1 + 1) * M), w a =
        ∑ a ∈ Ico (x + M) (x + (k + 1) * M), w a +
          ∑ a ∈ Ico (x + (k + 1) * M) (x + (k + 1) * M + M), w a := by
      rw [show x + (k + 1 + 1) * M = x + (k + 1) * M + M by ring]
      exact (Finset.sum_Ico_consecutive _ (by nlinarith) (by omega)).symm
    have hs2 := wsum_Ico_split S r w x (x + k * M) (x + (k + 1) * M) (by nlinarith) (by nlinarith)
    have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
    have hCr : (0 : ℝ) ≤ C := by positivity
    have hstep : (C : ℝ) / M * ∑ a ∈ Ico (x + (k + 1) * M) (x + (k + 1) * M + M), w a ≤
        (C : ℝ) * w (x + (k + 1) * M) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hMr]
      nlinarith [ht]
    rw [hs1, hs2, mul_add]
    linarith

include hS in
/-- **Upper squeeze.** Over `k` whole periods starting at `x + M`, the weighted avoider sum is
at most `C/M` times the weight of the stretch shifted one period to the left. -/
theorem weighted_upper (hw : Antitone w) (x : ℕ) :
    ∀ k : ℕ,
      wsum S r w (Ico (x + ∏ p ∈ S, p) (x + ∏ p ∈ S, p + k * ∏ p ∈ S, p)) ≤
        ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) / (∏ p ∈ S, p : ℕ) *
          ∑ a ∈ Ico x (x + k * ∏ p ∈ S, p), w a
  | 0 => by simp [wsum]
  | k + 1 => by
    have ih := weighted_upper hw x k
    have hb := block_upper S hS r w hw (x + (∏ p ∈ S, p) + k * ∏ p ∈ S, p)
    set M := ∏ p ∈ S, p with hM
    set C := ∏ p ∈ S, (p - 1) with hC
    have hMpos : 0 < M := Finset.prod_pos fun p hp => (hS p hp).pos
    have ht := block_total_ge w hw (x + k * M) M
    have hwq : w (x + M + k * M) = w (x + k * M + M) := by rw [Nat.add_right_comm]
    have hs1 : wsum S r w (Ico (x + M) (x + M + (k + 1) * M)) =
        wsum S r w (Ico (x + M) (x + M + k * M)) +
          wsum S r w (Ico (x + M + k * M) (x + M + k * M + M)) := by
      rw [show x + M + (k + 1) * M = x + M + k * M + M by ring]
      exact wsum_Ico_split S r w _ _ _ (by omega) (by omega)
    have hs2 : ∑ a ∈ Ico x (x + (k + 1) * M), w a =
        ∑ a ∈ Ico x (x + k * M), w a + ∑ a ∈ Ico (x + k * M) (x + k * M + M), w a := by
      rw [show x + (k + 1) * M = x + k * M + M by ring]
      exact (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
    have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
    have hCr : (0 : ℝ) ≤ C := by positivity
    have hstep : (C : ℝ) * w (x + M + k * M) ≤
        (C : ℝ) / M * ∑ a ∈ Ico (x + k * M) (x + k * M + M), w a := by
      rw [hwq, div_mul_eq_mul_div, le_div_iff₀ hMr]
      nlinarith [ht]
    rw [hs1, hs2, mul_add]
    linarith

include hS in
/-- **The residue choice moves weight by at most two periods' worth.** For a nonnegative
antitone weight, any two residue choices `r`, `r'` give weighted avoider sums over
`[x + M, x + M + kM)` that differ by at most `(C/M) * ∑_{x ≤ a < x + 2M} w a`,
uniformly in the number `k` of periods. -/
theorem residue_choice_gain_le (r' : ℕ → ℕ) (hw : Antitone w) (hw0 : ∀ a, 0 ≤ w a)
    (x k : ℕ) :
    wsum S r w (Ico (x + ∏ p ∈ S, p) (x + ∏ p ∈ S, p + k * ∏ p ∈ S, p)) -
        wsum S r' w (Ico (x + ∏ p ∈ S, p) (x + ∏ p ∈ S, p + k * ∏ p ∈ S, p)) ≤
      ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) / (∏ p ∈ S, p : ℕ) *
        ∑ a ∈ Ico x (x + 2 * ∏ p ∈ S, p), w a := by
  have hup := weighted_upper S hS r w hw x k
  have hlo := weighted_lower S hS r' w hw (x + ∏ p ∈ S, p) k
  set M := ∏ p ∈ S, p with hM
  set C := ∏ p ∈ S, (p - 1) with hC
  have hMpos : 0 < M := Finset.prod_pos fun p hp => (hS p hp).pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hCM : (0 : ℝ) ≤ (C : ℝ) / M := by positivity
  -- ∑_{[x, x+kM)} w ≤ ∑_{[x, x+2M)} w + ∑_{[x+2M, x+M+(k+1)M)} w
  have hsplit : ∑ a ∈ Ico x (x + k * M), w a ≤
      ∑ a ∈ Ico x (x + 2 * M), w a + ∑ a ∈ Ico (x + M + M) (x + M + (k + 1) * M), w a := by
    have e : x + M + M = x + 2 * M := by ring
    rw [e]
    have hsub : Ico x (x + k * M) ⊆ Ico x (x + 2 * M) ∪ Ico (x + 2 * M) (x + M + (k + 1) * M) := by
      intro a ha
      simp only [Finset.mem_Ico, Finset.mem_union] at ha ⊢
      by_cases h : a < x + 2 * M
      · left; omega
      · right; constructor
        · omega
        · nlinarith
    calc ∑ a ∈ Ico x (x + k * M), w a
        ≤ ∑ a ∈ Ico x (x + 2 * M) ∪ Ico (x + 2 * M) (x + M + (k + 1) * M), w a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hw0 a)
      _ = ∑ a ∈ Ico x (x + 2 * M), w a + ∑ a ∈ Ico (x + 2 * M) (x + M + (k + 1) * M), w a :=
          Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)
  nlinarith [mul_le_mul_of_nonneg_left hsplit hCM]

/-! ### Link to the rough terms of FC's `erdos_460.parts.iii` -/

/-- FC's `Proper`: some prime `p ≤ a` divides `n - a`. -/
def Proper (n a : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ≤ a ∧ p ∣ n - a

/-- Every rough offset `a ≥ z` (with `a < n`) avoids the residues of `n` modulo the primes up
to `z`: the small-prime sieve only ever removes rough candidates, never adds them. -/
theorem rough_avoids (n a z : ℕ) (hza : z ≤ a) (han : a < n) (hrough : ¬ Proper n a) :
    Avoids ((Finset.range (z + 1)).filter Nat.Prime) (fun _ => n) a := by
  intro p hp h
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  apply hrough
  refine ⟨p, hp.2, by omega, ?_⟩
  exact (Nat.modEq_iff_dvd' han.le).mp h

end weighted

/-! ### Kernel-checked examples -/

/-- Sven's step 4 residue: `n ≡ 12 (mod 30030)` kills every offset in `[14, 28)` using only
the primes through 13. -/
example : ∀ a ∈ Finset.Ico 14 28,
    ¬ Avoids ({2, 3, 5, 7, 11, 13} : Finset ℕ) (fun _ => 12) a := by decide

/-- Period rigidity at `M = 30`: a window of 30 consecutive integers has exactly
`1 * 2 * 4 = 8` avoiders, for two different residue choices. -/
example : ((Finset.Ico 7 37).filter (Avoids ({2, 3, 5} : Finset ℕ) (fun _ => 0))).card = 8 := by
  decide
example : ((Finset.Ico 7 37).filter (Avoids ({2, 3, 5} : Finset ℕ) (fun p => p - 1))).card = 8 := by
  decide

end Erdos460Bounded
