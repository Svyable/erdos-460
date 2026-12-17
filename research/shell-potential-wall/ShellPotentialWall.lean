/-!
# Erdős #460 — shell-potential wall (finite core, core-only Lean)

Backwards induction from the apex `S(n) ≥ c·log log n − O(1)`:
dyadic shells `A < a ≤ 2A`, shell mass `s(A) = Σ_{selected a in shell} 1/a`,
claimed-prime potential `u(A) = ∏_{p ≤ 2A, p claimed by offset ≤ 2A or p ∣ n} (1 − 1/p)`.
The naive uniform shell lemma `s(A) + C·(u(A) − u(2A)) ≥ c·u(A)` would sum
(telescoping potential drop + Mertens `u(A) ≳ 1/log A`) to the apex.
This file certifies, from first principles and with no Mathlib:

1. `blocker_le_offset` — every blocking prime for offset `a` is `≤ a`
   (so a dyadic shell only sees primes `≤ 2A`);
2. `anchor_shell_blocked` — if every prime `≤ 2A` divides `n`, then every
   offset `A < a ≤ 2A` is blocked by the anchor `0`.  For primorial `n`
   this makes `s(A) = 0` throughout the anchor range while `u(A) ≍ 1/log A`
   and the potential drop is `O(1/(log A)^2)` (written, Mertens): the naive
   uniform shell lemma is FALSE, exactly in the anchor range;
3. `shell_sum_le` / `shell_sum_harmonic` — the abstract telescoping
   summation: a restricted shell lemma (above the anchor range) of the
   shape `u k ≤ 2·s k + (v k − v (k+1))`, with `u k` dominating a harmonic
   term, sums to a harmonic lower bound on `Σ s k` up to the total
   potential drop `v 0 − v K`.  Sequences are `Int`-valued (scaled), so the
   statement is exact and `omega`-checked; instantiation to the real
   `s, u, v` is written + computational, not Lean-checked here.

Nothing here proves divergence of `S(n)`.  The restricted shell lemma
above the anchor range is the named flip lemma (conditional, unproved).
-/

namespace ShellPotentialWall

/-- Primality from first principles (core Lean has no `Nat.Prime`). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Every `a ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd : ∀ a : Nat, 2 ≤ a → ∃ p, IsPrime p ∧ p ∣ a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha
    cases Classical.em (∀ d : Nat, d ∣ a → d = 1 ∨ d = a) with
    | inl h => exact ⟨a, ⟨ha, h⟩, Nat.dvd_refl a⟩
    | inr h =>
      have hex : ∃ d, d ∣ a ∧ d ≠ 1 ∧ d ≠ a := by
        cases Classical.em (∃ d, d ∣ a ∧ d ≠ 1 ∧ d ≠ a) with
        | inl e => exact e
        | inr e =>
          exfalso
          apply h
          intro d hd
          cases Classical.em (d = 1) with
          | inl e1 => exact Or.inl e1
          | inr e1 =>
            cases Classical.em (d = a) with
            | inl e2 => exact Or.inr e2
            | inr e2 => exact absurd ⟨d, hd, e1, e2⟩ e
      obtain ⟨d, hd, hd1, hda⟩ := hex
      have hdpos : 0 < d := by
        cases Nat.eq_zero_or_pos d with
        | inl h0 =>
          subst h0
          simp at hd
          omega
        | inr h0 => exact h0
      have hd2 : 2 ≤ d := by omega
      have hdle : d ≤ a := Nat.le_of_dvd (by omega) hd
      have hdlt : d < a := by omega
      obtain ⟨p, hpp, hpd⟩ := ih d hdlt hd2
      exact ⟨p, hpp, Nat.dvd_trans hpd hd⟩

/-- Blocker localization: if prime `p` divides both `n − a` and `n − b`
with `b < a < n`, then `p ≤ a − b < a`.  In particular a dyadic shell
`A < a ≤ 2A` can only be blocked by primes `≤ 2A`. -/
theorem blocker_le_offset {n a b p : Nat} (hb : b < a) (ha : a < n)
    (hpa : p ∣ n - a) (hpb : p ∣ n - b) (_hp : 2 ≤ p) : p ≤ a - b := by
  have hdiff : p ∣ (n - b) - (n - a) := Nat.dvd_sub hpb hpa
  have heq : (n - b) - (n - a) = a - b := by omega
  rw [heq] at hdiff
  exact Nat.le_of_dvd (by omega) hdiff

/-- Anchor blocker localization: if `p ∣ n` and `p ∣ n − a` with
`0 < a < n`, then `p ∣ a`, hence `p ≤ a`. -/
theorem anchor_blocker_dvd_offset {n a p : Nat} (ha0 : 0 < a) (ha : a < n)
    (hpn : p ∣ n) (hpa : p ∣ n - a) : p ∣ a ∧ p ≤ a := by
  have h : p ∣ n - (n - a) := Nat.dvd_sub hpn hpa
  have heq : n - (n - a) = a := by omega
  rw [heq] at h
  exact ⟨h, Nat.le_of_dvd ha0 h⟩

/-- Anchor shell emptiness (the falsifier core): if every prime `≤ 2A`
divides `n`, then every offset `a` with `A < a ≤ 2A` and `a < n` shares a
prime factor with the anchor `n` itself, i.e. `gcd (n − a) n ≠ 1` in the
witnessed form `∃ p, IsPrime p ∧ p ∣ n ∧ p ∣ n − a`.  Hence no offset in
the shell is selected and the shell mass is `0`. -/
theorem anchor_shell_blocked {n A a : Nat}
    (hanchor : ∀ p : Nat, IsPrime p → p ≤ 2 * A → p ∣ n)
    (hAa : A < a) (haA : a ≤ 2 * A) (_ha : a < n) (_hA : 1 ≤ A) :
    ∃ p, IsPrime p ∧ p ∣ n ∧ p ∣ n - a := by
  have ha2 : 2 ≤ a := by omega
  obtain ⟨p, hpp, hpd⟩ := exists_prime_dvd a ha2
  have hple : p ≤ a := Nat.le_of_dvd (by omega) hpd
  have hpn : p ∣ n := hanchor p hpp (by omega)
  have hpsub : p ∣ n - a := Nat.dvd_sub hpn hpd
  exact ⟨p, hpp, hpn, hpsub⟩

/-- Boundary control: the anchor hypothesis is load-bearing.  With
`A = 8`, `a = 17` (prime, `> 2A`), no prime `≤ 2A` need divide `a`; the
statement above cannot be extended past the shell.  Certified here as:
every prime divisor of `17` equals `17`. -/
theorem boundary_prime_17 {p : Nat} (hpp : IsPrime p) (hpd : p ∣ 17) :
    p = 17 := by
  have hp2 : 2 ≤ p := hpp.1
  have hple : p ≤ 17 := Nat.le_of_dvd (by omega) hpd
  have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨
      p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨
      p = 16 ∨ p = 17 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
      | rfl
      | (exfalso; exact (by decide : ¬ (2 ∣ 17)) hpd)
      | (exfalso; exact (by decide : ¬ (3 ∣ 17)) hpd)
      | (exfalso; exact (by decide : ¬ (4 ∣ 17)) hpd)
      | (exfalso; exact (by decide : ¬ (5 ∣ 17)) hpd)
      | (exfalso; exact (by decide : ¬ (6 ∣ 17)) hpd)
      | (exfalso; exact (by decide : ¬ (7 ∣ 17)) hpd)
      | (exfalso; exact (by decide : ¬ (8 ∣ 17)) hpd)
      | (exfalso; exact (by decide : ¬ (9 ∣ 17)) hpd)
      | (exfalso; exact (by decide : ¬ (10 ∣ 17)) hpd)
      | (exfalso; exact (by decide : ¬ (11 ∣ 17)) hpd)
      | (exfalso; exact (by decide : ¬ (12 ∣ 17)) hpd)
      | (exfalso; exact (by decide : ¬ (13 ∣ 17)) hpd)
      | (exfalso; exact (by decide : ¬ (14 ∣ 17)) hpd)
      | (exfalso; exact (by decide : ¬ (15 ∣ 17)) hpd)
      | (exfalso; exact (by decide : ¬ (16 ∣ 17)) hpd)

/-- Finite sum of an `Int` sequence over `k < K` (scaled shell data). -/
def sumTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | K + 1 => sumTo f K + f K

/-- Pointwise domination sums. -/
theorem sumTo_le_sumTo {f g : Nat → Int} (K : Nat)
    (h : ∀ k, k < K → f k ≤ g k) : sumTo f K ≤ sumTo g K := by
  induction K with
  | zero => simp [sumTo]
  | succ K ih =>
    have ih' := ih (fun k hk => h k (by omega))
    have hK := h K (by omega)
    simp only [sumTo]
    omega

/-- Telescoping potential drop. -/
theorem sumTo_drop (v : Nat → Int) (K : Nat) :
    sumTo (fun k => v k - v (k + 1)) K = v 0 - v K := by
  induction K with
  | zero => simp [sumTo]
  | succ K ih =>
    simp only [sumTo]
    omega

/-- Abstract shell summation: if every shell satisfies
`u k ≤ 2·s k + (v k − v (k+1))` (potential `u` paid by twice the shell
mass plus the charged potential drop `v k − v (k+1)`), then the total
potential is paid by twice the total shell mass plus the total drop. -/
theorem shell_sum_le {s u v : Nat → Int} (K : Nat)
    (h : ∀ k, k < K → u k ≤ 2 * s k + (v k - v (k + 1))) :
    sumTo u K ≤ 2 * sumTo s K + (v 0 - v K) := by
  induction K with
  | zero => simp [sumTo]
  | succ K ih =>
    have ih' := ih (fun k hk => h k (by omega))
    have hK := h K (by omega)
    simp only [sumTo]
    omega

/-- Harmonic corollary: if moreover `u k` dominates a harmonic-scale
sequence `h k` pointwise, the harmonic total is paid by shell mass plus
total potential drop.  With `h k ≍ 1/k` (Mertens, written) and bounded
total drop, this is the apex shape `Σ s k ≳ log K`. -/
theorem shell_sum_harmonic {s u v h : Nat → Int} (K : Nat)
    (hdom : ∀ k, k < K → h k ≤ u k)
    (hpay : ∀ k, k < K → u k ≤ 2 * s k + (v k - v (k + 1))) :
    sumTo h K ≤ 2 * sumTo s K + (v 0 - v K) := by
  have h1 := sumTo_le_sumTo K hdom
  have h2 := shell_sum_le K hpay
  omega

/-- Falsifier control for the summation shape: without the potential-drop
term the per-shell payment is not summable for free — constant potential
`u k = 1`, zero shell mass `s k = 0`, zero drop violates the shell
inequality at every shell.  The drop term (or shell mass) is load-bearing. -/
theorem drop_term_load_bearing (K : Nat) (hK : 0 < K) :
    ¬ (∀ k, k < K → (1 : Int) ≤ 2 * 0 + ((0 : Int) - 0)) := by
  intro h
  have := h 0 hK
  omega

end ShellPotentialWall

#print axioms ShellPotentialWall.exists_prime_dvd
#print axioms ShellPotentialWall.blocker_le_offset
#print axioms ShellPotentialWall.anchor_blocker_dvd_offset
#print axioms ShellPotentialWall.anchor_shell_blocked
#print axioms ShellPotentialWall.boundary_prime_17
#print axioms ShellPotentialWall.sumTo_le_sumTo
#print axioms ShellPotentialWall.sumTo_drop
#print axioms ShellPotentialWall.shell_sum_le
#print axioms ShellPotentialWall.shell_sum_harmonic
#print axioms ShellPotentialWall.drop_term_load_bearing
