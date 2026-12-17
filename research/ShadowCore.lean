/-!
# Erdős #460 — clean-room shadow geometry (Lamport spec, finite core)

First-principles pass, no literature.  Offset `0` is selected; scanning
`a = 1, …, n-1`, offset `a` is selected iff `gcd (n-a) (n-b) = 1` for every
previously selected `b` (including `0`).

Geometric picture: a prime `p ∣ n-b` claimed at selected owner `b` casts a
shadow ray `{a > b : p ∣ a - b}`.  This file pins the exact spec as a
predicate `Greedy n B` (no construction is assumed) and proves, core-only:

* `one_selected`, `selected_coprime_anchor` — offset 1 always pays; selected
  offsets are coprime to `n`.
* `shadow_witness` — every rejection has an earlier selected owner whose
  gcd exceeds 1 (the shadow is real, not a fake assignment).
* `prime_shadow_dvd` — a shared prime divides the offset gap `a - b`.
* `residue_unique` — one shadow ray contains at most one selected point;
  if `p ∣ n` it contains none (the anchor's shadow).
* `rough_forced` — if every prime divisor of `n-a` exceeds `a`, `a` is
  selected.  Corollary `upper_prime_forced`: primes `p` with `n/2 < p < n`
  force offset `n-p`.
* `simultaneous_primes_mul_dvd` / `large_prime_alone` — all prime divisors
  of `n-b` claim simultaneously at `b`, so two distinct ones multiply into
  `n-b`; a prime above `(n-b)/2` claims alone.

Exact wall (not proved here, see companion note): these are necessary
conditions on a greedy history.  The missing implication is a uniform
statement — cheap owners' shadows plus the anchor shadow cannot cover all
but bounded reciprocal mass at the same `n` — or an explicit bounded-cost
endpoint sequence.  Nothing here decides divergence.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460Shadow

/-- Elementary primality, from scratch (core-only file). -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Lamport spec of the anchored greedy history at endpoint `n`.
`B a` means offset `a` is selected.  Existence of such a `B` is not
assumed in any theorem below; every result is conditional on the spec. -/
def Greedy (n : Nat) (B : Nat → Prop) : Prop :=
  B 0 ∧ (∀ a : Nat, B a → a < n) ∧
    ∀ a : Nat, 0 < a → a < n →
      (B a ↔ ∀ b : Nat, B b → b < a → Nat.gcd (n - a) (n - b) = 1)

theorem dvd_trans' {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  exact ⟨x * y, by rw [hy, hx, Nat.mul_assoc]⟩

theorem dvd_one {d : Nat} (h : d ∣ 1) : d = 1 := by
  have hle : d ≤ 1 := Nat.le_of_dvd (by decide) h
  obtain ⟨k, hk⟩ := h
  cases d with
  | zero => simp at hk
  | succ d => omega

theorem gcd_pos_of_pos_left {m n : Nat} (hm : 0 < m) : 0 < Nat.gcd m n := by
  rcases Nat.eq_zero_or_pos (Nat.gcd m n) with h | h
  · have hdvd : Nat.gcd m n ∣ m := Nat.gcd_dvd_left m n
    rw [h] at hdvd
    obtain ⟨k, hk⟩ := hdvd
    simp at hk
    omega
  · exact h

/-- Every integer `> 1` has a prime divisor (own `Prime`). -/
theorem exists_prime_dvd : ∀ m : Nat, 1 < m → ∃ p : Nat, Prime p ∧ p ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm
    by_cases hprime : Prime m
    · exact ⟨m, hprime, ⟨1, (Nat.mul_one m).symm⟩⟩
    · -- m is not prime: some divisor d is neither 1 nor m, and 1 < d < m.
      have hex : ∃ d : Nat, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        refine Classical.byContradiction ?_
        intro hcon
        apply hprime
        constructor
        · omega
        · intro d hd
          by_cases h1 : d = 1
          · exact Or.inl h1
          · right
            refine Classical.byContradiction ?_
            intro hdm
            exact hcon ⟨d, hd, h1, hdm⟩
      obtain ⟨d, hdvd, hd1, hdm⟩ := hex
      have hdle : d ≤ m := Nat.le_of_dvd (by omega) hdvd
      have hdpos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · rw [h] at hdvd
          obtain ⟨k, hk⟩ := hdvd
          simp at hk
          omega
        · exact h
      have hdgt : 1 < d := by omega
      have hdlt : d < m := by omega
      obtain ⟨p, hp, hpd⟩ := ih d hdlt hdgt
      exact ⟨p, hp, dvd_trans' hpd hdvd⟩

/-- Offset 1 is always selected: `gcd (n-1) n = 1`. -/
theorem one_selected {n : Nat} {B : Nat → Prop} (hB : Greedy n B) (hn : 2 ≤ n) :
    B 1 := by
  obtain ⟨h0, -, hiff⟩ := hB
  rw [hiff 1 (by decide) (by omega)]
  intro b hb hb1
  have hb0 : b = 0 := by omega
  subst hb0
  -- gcd (n-1) (n-0) = 1: any common divisor divides n - (n-1) = 1.
  have h1 : Nat.gcd (n - 1) (n - 0) ∣ n - 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (n - 1) (n - 0) ∣ n - 0 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (n - 1) (n - 0) ∣ (n - 0) - (n - 1) := Nat.dvd_sub h2 h1
  have h4 : (n - 0) - (n - 1) = 1 := by omega
  rw [h4] at h3
  exact dvd_one h3

/-- A selected positive offset is coprime to the endpoint. -/
theorem selected_coprime_anchor {n a : Nat} {B : Nat → Prop}
    (hB : Greedy n B) (ha : B a) (ha0 : 0 < a) : Nat.gcd a n = 1 := by
  obtain ⟨h0, hlt, hiff⟩ := hB
  have han : a < n := hlt a ha
  have hsel : Nat.gcd (n - a) (n - 0) = 1 :=
    (hiff a ha0 han).mp ha 0 h0 (by omega)
  -- gcd a n divides n - a and n, hence divides gcd (n-a) n = 1.
  have hd1 : Nat.gcd a n ∣ a := Nat.gcd_dvd_left a n
  have hd2 : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
  have hd3 : Nat.gcd a n ∣ n - a := Nat.dvd_sub hd2 hd1
  have hd4 : Nat.gcd a n ∣ Nat.gcd (n - a) (n - 0) := by
    apply Nat.dvd_gcd hd3
    simpa using hd2
  rw [hsel] at hd4
  exact dvd_one hd4

/-- Anchor shadow: a prime dividing both `a` and `n` blocks offset `a`. -/
theorem anchor_block {n a p : Nat} {B : Nat → Prop}
    (hB : Greedy n B) (hp : Prime p) (hpa : p ∣ a) (hpn : p ∣ n)
    (ha0 : 0 < a) (_han : a < n) : ¬ B a := by
  intro ha
  have hcop : Nat.gcd a n = 1 := selected_coprime_anchor hB ha ha0
  have hdvd : p ∣ Nat.gcd a n := Nat.dvd_gcd hpa hpn
  rw [hcop] at hdvd
  have hp1 : p = 1 := dvd_one hdvd
  have hp2 : 2 ≤ p := hp.1
  omega

/-- Every rejection is shadowed by a genuine earlier selected owner. -/
theorem shadow_witness {n a : Nat} {B : Nat → Prop}
    (hB : Greedy n B) (ha0 : 0 < a) (han : a < n) (hreject : ¬ B a) :
    ∃ b : Nat, B b ∧ b < a ∧ 1 < Nat.gcd (n - a) (n - b) := by
  obtain ⟨-, -, hiff⟩ := hB
  refine Classical.byContradiction ?_
  intro hcon
  apply hreject
  rw [hiff a ha0 han]
  intro b hb hba
  refine Classical.byContradiction ?_
  intro hne
  apply hcon
  refine ⟨b, hb, hba, ?_⟩
  have hpos : 0 < Nat.gcd (n - a) (n - b) :=
    gcd_pos_of_pos_left (by omega)
  omega

/-- A prime claimed at `b` shadows exactly the offsets `a ≡ b (mod p)`:
if `p ∣ n-a` and `p ∣ n-b` with `b < a`, then `p ∣ a - b`. -/
theorem prime_shadow_dvd {n a b p : Nat} (hba : b < a) (han : a ≤ n)
    (hpa : p ∣ n - a) (hpb : p ∣ n - b) : p ∣ a - b := by
  have h : p ∣ (n - b) - (n - a) := Nat.dvd_sub hpb hpa
  have heq : (n - b) - (n - a) = a - b := by omega
  rwa [heq] at h

/-- One shadow ray, at most one selected point: two distinct selected
positive offsets cannot both lie in the residue class `n (mod p)`. -/
theorem residue_unique {n a b p : Nat} {B : Nat → Prop}
    (hB : Greedy n B) (hp : Prime p) (ha : B a) (hb : B b)
    (ha0 : 0 < a) (hab : a < b) (hpa : p ∣ n - a) : ¬ p ∣ n - b := by
  intro hpb
  obtain ⟨-, hlt, hiff⟩ := hB
  have hbn : b < n := hlt b hb
  have hb0 : 0 < b := by omega
  have hsel : Nat.gcd (n - b) (n - a) = 1 :=
    (hiff b hb0 hbn).mp hb a ha hab
  have hdvd : p ∣ Nat.gcd (n - b) (n - a) := Nat.dvd_gcd hpb hpa
  rw [hsel] at hdvd
  have hp1 : p = 1 := dvd_one hdvd
  have hp2 : 2 ≤ p := hp.1
  omega

/-- Rough offsets are forced: if every prime divisor of `n-a` exceeds `a`,
no earlier owner can shadow `a` (a shadowing prime would divide the gap
`a - b < a`). -/
theorem rough_forced {n a : Nat} {B : Nat → Prop}
    (hB : Greedy n B) (ha0 : 0 < a) (han : a < n)
    (hrough : ∀ p : Nat, Prime p → p ∣ n - a → a < p) : B a := by
  obtain ⟨-, -, hiff⟩ := hB
  rw [hiff a ha0 han]
  intro b hb hba
  refine Classical.byContradiction ?_
  intro hne
  have hpos : 0 < Nat.gcd (n - a) (n - b) :=
    gcd_pos_of_pos_left (by omega)
  have hgt : 1 < Nat.gcd (n - a) (n - b) := by omega
  obtain ⟨p, hp, hpdvd⟩ := exists_prime_dvd _ hgt
  have hpa : p ∣ n - a := dvd_trans' hpdvd (Nat.gcd_dvd_left _ _)
  have hpb : p ∣ n - b := dvd_trans' hpdvd (Nat.gcd_dvd_right _ _)
  have hgap : p ∣ a - b := prime_shadow_dvd hba (by omega) hpa hpb
  have hple : p ≤ a - b := Nat.le_of_dvd (by omega) hgap
  have hap : a < p := hrough p hp hpa
  omega

/-- Upper-half primes are forced: prime `p` with `n < 2p` and `p < n`
forces selection of offset `n - p`. -/
theorem upper_prime_forced {n p : Nat} {B : Nat → Prop}
    (hB : Greedy n B) (hp : Prime p) (hpn : p < n) (hhalf : n < 2 * p) :
    B (n - p) := by
  apply rough_forced hB (by omega) (by omega)
  intro q hq hqdvd
  have heq : n - (n - p) = p := by omega
  rw [heq] at hqdvd
  rcases hp.2 q hqdvd with h1 | hqp
  · have hq2 : 2 ≤ q := hq.1
    omega
  · omega

/-- Simultaneity budget: two distinct primes dividing `n - b` claim at the
same owner `b`, and their product divides `n - b`. -/
theorem simultaneous_primes_mul_dvd {m p q : Nat}
    (hp : Prime p) (hq : Prime q) (hpq : p ≠ q)
    (hpm : p ∣ m) (hqm : q ∣ m) : p * q ∣ m := by
  have hcop : Nat.Coprime p q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
    rcases hp.2 _ hdvd with h1 | hp'
    · exact h1
    · -- gcd p q = p, so p ∣ q, forcing p = 1 or p = q; both excluded.
      have hpdvdq : p ∣ q := by
        have h : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
        rwa [hp'] at h
      rcases hq.2 p hpdvdq with h1 | hpq'
      · have hp2 : 2 ≤ p := hp.1
        omega
      · exact absurd hpq' hpq
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hpm hqm

/-- A prime above half of `n - b` claims alone at owner `b`: no second
distinct prime divides `n - b`. -/
theorem large_prime_alone {m p q : Nat}
    (hp : Prime p) (hq : Prime q) (hpq : p ≠ q)
    (hpm : p ∣ m) (hqm : q ∣ m) (hm : 0 < m) : 2 * p ≤ m := by
  have hprod : p * q ∣ m := simultaneous_primes_mul_dvd hp hq hpq hpm hqm
  have hle : p * q ≤ m := Nat.le_of_dvd hm hprod
  have hq2 : 2 ≤ q := hq.1
  have hmul : 2 * p ≤ q * p := Nat.mul_le_mul_right p hq2
  have hcomm : q * p = p * q := Nat.mul_comm q p
  omega

/-! ### Controls: positive, falsifier, boundary -/

/-- Boundary: `p = n/2` is not forced.  At `n = 10`, offset `5`
(the upper-half boundary prime) is anchor-blocked. -/
theorem boundary_half_not_forced {B : Nat → Prop} (hB : Greedy 10 B) :
    ¬ B 5 := by
  intro h5
  have hcop : Nat.gcd 5 10 = 1 := selected_coprime_anchor hB h5 (by decide)
  exact (by decide : ¬ Nat.gcd 5 10 = 1) hcop

/-- Falsifier control: the shell `(1, 17)` at the primorial endpoint
`30030` is empty at its first point — offset `2` is anchor-blocked, so no
naive "every dyadic shell pays" claim survives. -/
theorem primorial_shell_falsifier {B : Nat → Prop} (hB : Greedy 30030 B) :
    ¬ B 2 ∧ B 1 := by
  constructor
  · intro h2
    have hcop : Nat.gcd 2 30030 = 1 :=
      selected_coprime_anchor hB h2 (by decide)
    exact (by decide : ¬ Nat.gcd 2 30030 = 1) hcop
  · exact one_selected hB (by decide)

#print axioms one_selected
#print axioms selected_coprime_anchor
#print axioms anchor_block
#print axioms shadow_witness
#print axioms prime_shadow_dvd
#print axioms residue_unique
#print axioms rough_forced
#print axioms upper_prime_forced
#print axioms simultaneous_primes_mul_dvd
#print axioms large_prime_alone
#print axioms boundary_half_not_forced
#print axioms primorial_shell_falsifier

end Erdos460Shadow
