/-
Erdős 460(iii), short-range lemmas: exact survival counts for one and two
offsets under a uniform residue modulo a product of distinct primes.

INTERNAL RESULT. This is a supporting lemma for the 460(iii) attack, not a
submission and not a proof of any FC statement.
-/
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Prime.Basic

namespace Erdos460.ShortRange

open Finset

/-- Counting residues in one period is multiplicative for coprime moduli:
`x ↦ (x % m, x % k)` is a bijection from `[0, m*k)` onto `[0,m) × [0,k)`. -/
theorem card_filter_mod_mul {m k : ℕ} (hmk : Nat.Coprime m k) (hm : 0 < m) (hk : 0 < k)
    (P R : ℕ → Bool) :
    ((range (m * k)).filter (fun x => P (x % m) = true ∧ R (x % k) = true)).card =
      ((range m).filter (fun u => P u = true)).card *
        ((range k).filter (fun v => R v = true)).card := by
  rw [← card_product]
  apply card_bij (fun x _ => (x % m, x % k))
  · intro x hx
    simp only [mem_filter, mem_range, mem_product] at hx ⊢
    exact ⟨⟨Nat.mod_lt _ hm, hx.2.1⟩, ⟨Nat.mod_lt _ hk, hx.2.2⟩⟩
  · intro x hx y hy hxy
    simp only [mem_filter, mem_range, Prod.mk.injEq] at hx hy hxy
    have h1 : x ≡ y [MOD m] := hxy.1
    have h2 : x ≡ y [MOD k] := hxy.2
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hmk).1 ⟨h1, h2⟩
    exact Nat.ModEq.eq_of_lt_of_lt h hx.1 hy.1
  · rintro ⟨u, v⟩ huv
    simp only [mem_product, mem_filter, mem_range] at huv
    obtain ⟨⟨hu, hPu⟩, ⟨hv, hRv⟩⟩ := huv
    let c := Nat.chineseRemainder hmk u v
    have hc := c.2
    have hcu : (c : ℕ) % m = u := by
      have := hc.1
      unfold Nat.ModEq at this
      rw [this, Nat.mod_eq_of_lt hu]
    have hcv : (c : ℕ) % k = v := by
      have := hc.2
      unfold Nat.ModEq at this
      rw [this, Nat.mod_eq_of_lt hv]
    refine ⟨c, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      refine ⟨Nat.chineseRemainder_lt_mul hmk u v hm.ne' hk.ne', ?_, ?_⟩
      · rw [hcu]; exact hPu
      · rw [hcv]; exact hRv
    · simp [hcu, hcv]

/-- Distinct primes in a finset are coprime to the product of the others. -/
theorem coprime_prod_of_not_mem {q : ℕ} {Q : Finset ℕ} (hq : q.Prime)
    (hQ : ∀ p ∈ Q, p.Prime) (hqQ : q ∉ Q) : Nat.Coprime q (∏ p ∈ Q, p) := by
  apply Nat.Coprime.prod_right
  intro p hp
  exact (Nat.coprime_primes hq (hQ p hp)).2 (fun h => hqQ (h ▸ hp))

theorem prod_pos_of_primes {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) :
    0 < ∏ p ∈ Q, p :=
  Finset.prod_pos (fun p hp => (hQ p hp).pos)

/-- CRT counting for any family of independent coordinate tests:
over one full period of `∏ Q`, the number of residues passing every
coordinate test is the product of the local counts. -/
theorem card_filter_forall_mod (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (S : ℕ → ℕ → Bool) :
    ((range (∏ p ∈ Q, p)).filter (fun x => ∀ p ∈ Q, S p (x % p) = true)).card =
      ∏ p ∈ Q, ((range p).filter (fun r => S p r = true)).card := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert q Q hqQ ih =>
    have hq : q.Prime := hQ q (mem_insert_self q Q)
    have hQ' : ∀ p ∈ Q, p.Prime := fun p hp => hQ p (mem_insert_of_mem hp)
    rw [prod_insert hqQ, prod_insert hqQ]
    have hK := prod_pos_of_primes hQ'
    have hcop := coprime_prod_of_not_mem hq hQ' hqQ
    have key := card_filter_mod_mul hcop hq.pos hK (S q)
      (fun y => decide (∀ p ∈ Q, S p (y % p) = true))
    have hfilt :
        (range (q * ∏ p ∈ Q, p)).filter (fun x => ∀ p ∈ insert q Q, S p (x % p) = true) =
        (range (q * ∏ p ∈ Q, p)).filter (fun x => S q (x % q) = true ∧
          decide (∀ p ∈ Q, S p (x % (∏ p ∈ Q, p) % p) = true) = true) := by
      apply Finset.filter_congr
      intro x _
      simp only [mem_insert, forall_eq_or_imp, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun p hp => ?_⟩
        rw [Nat.mod_mod_of_dvd _ (Finset.dvd_prod_of_mem _ hp)]
        exact h2 p hp
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun p hp => ?_⟩
        have := h2 p hp
        rwa [Nat.mod_mod_of_dvd _ (Finset.dvd_prod_of_mem _ hp)] at this
    rw [hfilt, key, ← ih hQ']
    simp only [decide_eq_true_eq]

/-- In a prime period, avoiding one residue leaves `p - 1` residues. -/
theorem card_avoid_one {p c : ℕ} (hc : c < p) :
    ((range p).filter (fun r => decide (r ≠ c) = true)).card = p - 1 := by
  have : (range p).filter (fun r => decide (r ≠ c) = true) = (range p).erase c := by
    ext r; simp [and_comm]
  rw [this, card_erase_of_mem (mem_range.mpr hc), card_range]

/-- Avoiding two residues leaves `p - 1` residues if they coincide, else `p - 2`. -/
theorem card_avoid_two {p c c' : ℕ} (hc : c < p) (hc' : c' < p) :
    ((range p).filter (fun r => decide (r ≠ c ∧ r ≠ c') = true)).card =
      if c = c' then p - 1 else p - 2 := by
  have : (range p).filter (fun r => decide (r ≠ c ∧ r ≠ c') = true) =
      ((range p).erase c).erase c' := by
    ext r; simp only [mem_filter, mem_range, mem_erase, decide_eq_true_eq]; tauto
  rw [this]
  split_ifs with h
  · subst h
    rw [erase_eq_of_notMem (notMem_erase c _), card_erase_of_mem (mem_range.mpr hc),
      card_range]
  · rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm h, mem_range.mpr hc'⟩),
      card_erase_of_mem (mem_range.mpr hc), card_range]
    omega

/-- For `a ≤ n`, the prime `p` divides `n - a` exactly when `n ≡ a (mod p)`. -/
theorem dvd_sub_iff_mod_eq {p n a : ℕ} (han : a ≤ n) :
    p ∣ n - a ↔ n % p = a % p := by
  rw [← Nat.modEq_iff_dvd' han]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- **Single-offset survival (exact).** Over one period of a product of
distinct primes, the residues `n` with `n ≢ d (mod p)` for every `p ∈ Q`
number exactly `∏ (p - 1)`; i.e. survival probability `∏ (1 - 1/p)`. -/
theorem single_survival_count (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (d : ℕ) :
    ((range (∏ p ∈ Q, p)).filter (fun n => ∀ p ∈ Q, n % p ≠ d % p)).card =
      ∏ p ∈ Q, (p - 1) := by
  have h := card_filter_forall_mod Q hQ (fun p r => decide (r ≠ d % p))
  have hf : (range (∏ p ∈ Q, p)).filter (fun n => ∀ p ∈ Q, n % p ≠ d % p) =
      (range (∏ p ∈ Q, p)).filter
        (fun x => ∀ p ∈ Q, (fun p r => decide (r ≠ d % p)) p (x % p) = true) := by
    apply Finset.filter_congr; intro x _; simp
  rw [hf, h]
  apply Finset.prod_congr rfl
  intro p hp
  exact card_avoid_one (Nat.mod_lt d (hQ p hp).pos)

/-- **Pairwise survival (exact).** Over one period of a product of distinct
primes, the residues `n` avoiding both `d` and `e` modulo every `p ∈ Q`
number exactly `∏ (p - 1)` over primes with `d ≡ e (mod p)` times
`∏ (p - 2)` over the others; i.e. survival probability
`∏ (1 - 1/p) · ∏ (1 - 2/p)`. -/
theorem pair_survival_count (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (d e : ℕ) :
    ((range (∏ p ∈ Q, p)).filter
        (fun n => ∀ p ∈ Q, n % p ≠ d % p ∧ n % p ≠ e % p)).card =
      ∏ p ∈ Q, (if d % p = e % p then p - 1 else p - 2) := by
  have h := card_filter_forall_mod Q hQ (fun p r => decide (r ≠ d % p ∧ r ≠ e % p))
  have hf : (range (∏ p ∈ Q, p)).filter
        (fun n => ∀ p ∈ Q, n % p ≠ d % p ∧ n % p ≠ e % p) =
      (range (∏ p ∈ Q, p)).filter
        (fun x => ∀ p ∈ Q,
          (fun p r => decide (r ≠ d % p ∧ r ≠ e % p)) p (x % p) = true) := by
    apply Finset.filter_congr; intro x _; simp
  rw [hf, h]
  apply Finset.prod_congr rfl
  intro p hp
  exact card_avoid_two (Nat.mod_lt d (hQ p hp).pos) (Nat.mod_lt e (hQ p hp).pos)

/-- The same count phrased with divisibility of `n - a`, the form used by
FC's `Proper`/`Rough`: for representatives `n ≥ a`, offset `a` survives the
prime `p` iff `p ∤ n - a`. -/
theorem survives_iff {p n a : ℕ} (han : a ≤ n) :
    ¬ p ∣ n - a ↔ n % p ≠ a % p :=
  not_congr (dvd_sub_iff_mod_eq han)

/-! Kernel-checked sanity tests. -/

example : ((range 30).filter (fun n => ∀ p ∈ ({2, 3, 5} : Finset ℕ),
    n % p ≠ 14 % p ∧ n % p ≠ 20 % p)).card = 1 * 2 * 3 := by decide

example : ((range 30).filter (fun n => ∀ p ∈ ({2, 3, 5} : Finset ℕ),
    n % p ≠ 14 % p)).card = 1 * 2 * 4 := by decide

end Erdos460.ShortRange
