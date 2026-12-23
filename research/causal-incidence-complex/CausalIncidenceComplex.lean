/-
Height-filtered causal incidence complex for Erdős 460 (Sven's abstraction,
Dec 22, 2026). Core-only Lean: no Mathlib import.

* Rails: prime residue classes, represented by the prime itself; rail `p`
  passes through offset `a` at endpoint `n` when `p ∣ n - a`.
* Rungs: offsets where several rails intersect, a list of distinct primes
  all dividing `n - a`.
* Ladder: transport between earlier and later owners sharing a rail, each
  step respecting chronology (`a < b`).
* Helix: the same ladder viewed across dyadic shells `Nat.log2 a`, with the
  endpoint `n` fixed throughout.

The defining invariant is arithmetic capacity, not mere connectivity:
a rung carrying distinct primes `p₁, …, pₖ` satisfies `∏ pᵢ ≤ n - a`
(`capacity`), and two rungs sharing rails `p₁, …, pₖ` force
`∏ pᵢ ∣ b - a` (`separation`). Consequences proved here: a rough rung
carrying two rails above its own offset satisfies `a * a + a < n`
(`rough_two_rail_height`), and two distinct rungs below both of two shared
rails cannot exist (`no_two_common_rough_rails`).

Exact label: elementary mechanism theorems. Erdős 460 (i)/(iii) remain open;
nothing here claims closure, novelty, or priority.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.CausalIncidenceComplex

/-- A rail label: a prime, in elementary divisor form (core-only). -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A rung at offset `a` below endpoint `n`: distinct rails intersecting. -/
def Rung (n a : Nat) (ps : List Nat) : Prop :=
  a < n ∧ ps.Nodup ∧ (∀ p ∈ ps, IsPrime p) ∧ ∀ p ∈ ps, p ∣ n - a

/-- Height filter: every rail on the rung has height at most `H`. -/
def HeightFiltered (H : Nat) (ps : List Nat) : Prop :=
  ∀ p ∈ ps, p ≤ H

/-- A rough rung: every rail exceeds the offset itself. -/
def RoughRung (a : Nat) (ps : List Nat) : Prop :=
  ∀ p ∈ ps, a < p

/-- One ladder step: transport from earlier owner `a` to later owner `b`
along a shared rail `p`, respecting chronology and the fixed endpoint. -/
def LadderStep (n a b p : Nat) : Prop :=
  a < b ∧ b < n ∧ IsPrime p ∧ p ∣ n - a ∧ p ∣ n - b

/-- The ladder: reflexive-transitive transport at a fixed endpoint. -/
inductive Ladder (n : Nat) : Nat → Nat → Prop where
  | refl (a : Nat) : Ladder n a a
  | step {a b c p : Nat} : LadderStep n a b p → Ladder n b c → Ladder n a c

/-- Dyadic shell of an offset: its helix height. -/
def shell (a : Nat) : Nat := Nat.log2 a

/-- Distinct primes are coprime. -/
theorem coprime_of_prime_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (hne : p ≠ q) : Nat.Coprime p q := by
  unfold Nat.Coprime
  rcases hp.2 (Nat.gcd p q) (Nat.gcd_dvd_left p q) with h | h
  · exact h
  · exfalso
    have hpq : p ∣ q := h ▸ Nat.gcd_dvd_right p q
    rcases hq.2 p hpq with h1 | h1
    · have := hp.1; omega
    · exact hne h1

/-- The rails on a rung are pairwise coprime. -/
theorem pairwise_coprime_of_rung {n a : Nat} {ps : List Nat}
    (h : Rung n a ps) : List.Pairwise Nat.Coprime ps := by
  obtain ⟨_, hnd, hprime, _⟩ := h
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact coprime_of_prime_ne (hprime _ (List.getElem_mem hi))
    (hprime _ (List.getElem_mem hj))
    (fun heq => by
      have hij' := hnd.eq_of_getElem_eq hi hj heq
      omega)

/-- Coprimality to every factor gives coprimality to the product. -/
theorem coprime_prod {p : Nat} {ps : List Nat}
    (h : ∀ q ∈ ps, Nat.Coprime p q) : Nat.Coprime p ps.prod := by
  induction ps with
  | nil => exact Nat.coprime_one_right p
  | cons q ps ih =>
      rw [List.prod_cons]
      exact Nat.Coprime.mul_right (h q (by simp))
        (ih (fun r hr => h r (List.mem_cons_of_mem q hr)))

/-- Pairwise coprime divisors of `m` have product dividing `m`. -/
theorem prod_dvd_of_pairwise_coprime {ps : List Nat} {m : Nat}
    (hpair : List.Pairwise Nat.Coprime ps) (hdvd : ∀ p ∈ ps, p ∣ m) :
    ps.prod ∣ m := by
  induction ps with
  | nil => exact Nat.one_dvd m
  | cons p ps ih =>
      rw [List.pairwise_cons] at hpair
      rw [List.prod_cons]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (coprime_prod hpair.1)
        (hdvd p (by simp))
        (ih hpair.2 (fun q hq => hdvd q (List.mem_cons_of_mem p hq)))

/-- **Capacity invariant.** A rung carrying distinct primes `p₁, …, pₖ`
satisfies `∏ pᵢ ≤ n - a`. -/
theorem capacity {n a : Nat} {ps : List Nat} (h : Rung n a ps) :
    ps.prod ≤ n - a := by
  have han := h.1
  exact Nat.le_of_dvd (by omega) (prod_dvd_of_pairwise_coprime
    (pairwise_coprime_of_rung h) h.2.2.2)

/-- **Separation invariant.** Two rungs sharing rails `p₁, …, pₖ` require
`∏ pᵢ ∣ b - a`. -/
theorem separation {n a b : Nat} {ps : List Nat}
    (ha : Rung n a ps) (hb : Rung n b ps) (hab : a ≤ b) :
    ps.prod ∣ b - a := by
  apply prod_dvd_of_pairwise_coprime (pairwise_coprime_of_rung ha)
  intro p hp
  have h1 := ha.2.2.2 p hp
  have h2 := hb.2.2.2 p hp
  have hh := Nat.dvd_sub h1 h2
  have hbn := hb.1
  rwa [show (n - a) - (n - b) = b - a by omega] at hh

/-- A rough rung carrying two rails above its offset is height-limited:
`a * a + a < n`. Many large prime factors force a small offset. -/
theorem rough_two_rail_height {n a p q : Nat}
    (h : Rung n a [p, q]) (hp : a < p) (hq : a < q) :
    a * a + a < n := by
  have hcap : p * q ≤ n - a := by
    have hc := capacity h
    simpa [List.prod_cons] using hc
  have han := h.1
  by_cases ha0 : a = 0
  · subst ha0; simpa using han
  · have hmul : a * a < p * q := by
      calc a * a < p * a :=
              (Nat.mul_lt_mul_right (by omega : 0 < a)).mpr hp
        _ ≤ p * q := Nat.mul_le_mul_left p (by omega)
    omega

/-- Two distinct rungs strictly below both of two shared rails cannot
exist: separation would force `p * q ≤ b - a < b < p ≤ p * q`. -/
theorem no_two_common_rough_rails {n a b p q : Nat}
    (ha : Rung n a [p, q]) (hb : Rung n b [p, q])
    (hab : a < b) (hp : b < p) (hq : 1 < q) : False := by
  have hsep := separation ha hb (by omega)
  simp [List.prod_cons] at hsep
  have hle : p * q ≤ b - a := Nat.le_of_dvd (by omega) hsep
  have hpq : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
  omega

/-- Ladder transport never goes backwards in time. -/
theorem ladder_le {n a b : Nat} (h : Ladder n a b) : a ≤ b := by
  induction h with
  | refl a => exact Nat.le_refl a
  | step hstep _ ih => have := hstep.1; omega

/-- A ladder step strictly increases the offset and stays below the
endpoint: chronology and endpoint are preserved along the helix. -/
theorem ladder_step_chronology {n a b p : Nat} (h : LadderStep n a b p) :
    a < b ∧ b < n ∧ shell a ≤ shell b := by
  refine ⟨h.1, h.2.1, ?_⟩
  unfold shell
  have hab := h.1
  by_cases ha : a = 0
  · subst ha; rw [Nat.log2_zero]; exact Nat.zero_le _
  · rw [Nat.le_log2 (by omega : b ≠ 0)]
    exact Nat.le_trans (Nat.log2_self_le ha) (by omega)

/-- Capacity is preserved at every rung of the helix, at the same
endpoint `n`, whatever the shell. -/
theorem helix_capacity {n a : Nat} {ps : List Nat} (h : Rung n a ps) :
    ps.prod ≤ n - a ∧ a < n :=
  ⟨capacity h, h.1⟩

/-- Controls: empty rung, singleton rung, and the two-rail capacity
boundary are exact. -/
theorem controls :
    ([].prod ≤ 5) ∧ ([7].prod ≤ 21) ∧ ¬ ([2, 3].prod ≤ 5) := by
  decide

#print axioms capacity
#print axioms separation
#print axioms rough_two_rail_height
#print axioms no_two_common_rough_rails
#print axioms ladder_le
#print axioms ladder_step_chronology

end Erdos460.CausalIncidenceComplex
