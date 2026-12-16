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

/-- The mass of the first d positive offsets, in the existing zero-based indexing. -/
noncomputable def prefixMass (n d : ℕ) : ℝ := ∑ i ∈ range d, mark n i * weight i

noncomputable def prefixLoss (n d : ℕ) : ℝ :=
  ∑ i ∈ range d, (mark n i * (weight i - weight (i + 1)) + death n i * weight (i + 1))

/-- A widening window pays aging and prime expiry, but no right-edge exit. -/
theorem prefix_grows (n d : ℕ) :
    prefixMass n d - prefixMass (n + 1) (d + 1) = prefixLoss n d - 1 := by
  have hz : weight 0 = 1 := by simp [weight]
  have hsum :
      (∑ i ∈ range d, (mark n i * weight i - mark (n+1) (i+1) * weight (i+1))) =
      prefixLoss n d := by
    unfold prefixLoss
    apply sum_congr rfl
    intro i _
    linear_combination weight (i+1) * mark_shift n i
  unfold prefixMass
  rw [sum_range_succ', mark_one, hz, one_mul, ← hsum, sum_sub_distrib]
  ring

/-- Keeping the cutoff fixed adds exactly the weight of the exiting mark. -/
theorem prefix_fixed (n d : ℕ) :
    prefixMass n (d + 1) - prefixMass (n + 1) (d + 1) =
      prefixLoss n d + mark n d * weight d - 1 := by
  have h : prefixMass n (d + 1) = prefixMass n d + mark n d * weight d := by
    simp only [prefixMass, sum_range_succ]
  rw [h]
  linarith [prefix_grows n d]

/-- Trial division: a translate has no divisor between 2 and the offset. -/
def avoidsSmall (m : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 2 => (m % (d + 2) != 0) && avoidsSmall m (d + 1)

theorem avoidsSmall_iff (m d : ℕ) : avoidsSmall m d = true ↔ survives m d := by
  induction d with
  | zero =>
    exact iff_of_true rfl (fun p hp _ => hp.pos)
  | succ d ih =>
    cases d with
    | zero =>
      exact iff_of_true rfl (fun p hp _ => hp.one_lt)
    | succ d =>
      rw [avoidsSmall, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hmod, hs⟩ p hp hpd
        have hlt := hs p hp hpd
        by_contra h
        have he : p = d + 2 := by omega
        subst p
        simp [Nat.mod_eq_zero_of_dvd hpd] at hmod
      · intro hs
        refine ⟨?_, fun p hp hd => by have := hs p hp hd; omega⟩
        have hnd : ¬ d + 2 ∣ m := by
          intro hd
          have hne : d + 2 ≠ 1 := by omega
          have hprime := Nat.minFac_prime hne
          have hle := Nat.minFac_le (show 0 < d + 2 by omega)
          have hlt := hs _ hprime ((Nat.minFac_dvd (d + 2)).trans hd)
          omega
        simpa [Nat.dvd_iff_mod_eq_zero] using hnd

#print axioms avoidsSmall_iff

/-!
## Written consequence, not yet formalized: simultaneous primorial records

Use the same cutoff D at both endpoints. In one step there is one birth, at
most one boundary loss, and in-prefix deaths at eligible prime divisors of
the arriving endpoint. In two steps ending at an even endpoint, translates
that survive past age 1 are odd. Thus the only birth still present is at age
1, at most one old odd offset exits, and in-prefix deaths use odd divisors
of the arriving endpoint.

At a primorial P, every divisor prime in the applicable prefix pays its
death. For any earlier endpoint N, let q be its first missing prime. If
q ≤ D, N loses at least one death (count divisor primes up to D, or use the
bound k−1 distinct prime factors when D contains all k primes of P).
The boundary can recover at most one. If q > D, both endpoints have the
same residue tests on the right boundary: all primes up to that boundary
divide both N and P. A strict endpoint cutoff can only remove the smaller
endpoint's old mark. The expiry count for N cannot exceed P's either.

Consequently P maximizes the count drop at every common cutoff in one step,
and in two steps against earlier even endpoints. Finite summation by parts
extends the inequality to every nonnegative nonincreasing offset weight.
Neither arbitrary bands nor a three-step interval inherit the record.
This compares drops, not the remaining mass.
-/

def prefixCount (n D : ℕ) : ℤ :=
  ((List.range (D + 1)).filter (fun d => decide (0 < d ∧ d < n) &&
    avoidsSmall (n - d) d)).length

/-- The analogous record claim for three steps is false, even at multiples of three. -/
theorem three_step_falsifier :
    prefixCount 21 20 - prefixCount 24 20 = 2 ∧
    prefixCount 27 20 - prefixCount 30 20 = 1 := by
  constructor <;> decide +kernel

#print axioms prefix_grows
#print axioms prefix_fixed
#print axioms three_step_falsifier


/-- A smaller prime can block a prime offset only if it is missing from the endpoint. -/
theorem blocker_missing (n p q : ℕ) (hpn : p ≤ n) (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) (hblock : q ∣ n - p) : ¬ q ∣ n := by
  intro hdiv
  have he : n - (n - p) = p := by omega
  have h : q ∣ p := he ▸ Nat.dvd_sub hdiv hblock
  rcases (Nat.dvd_prime hp).mp h with h1 | h2
  · exact hq.ne_one h1
  · omega

/-- Once all smaller primes divide the endpoint, a prime offset survives
exactly when that prime does not divide the endpoint. -/
theorem prime_survives_iff_missing (n p : ℕ) (hpn : p ≤ n) (hp : p.Prime)
    (hbelow : ∀ q, q.Prime → q < p → q ∣ n) :
    survives (n - p) p ↔ ¬ p ∣ n := by
  constructor
  · intro h hd
    exact (Nat.lt_irrefl p) (h p hp (Nat.dvd_sub hd (dvd_refl p)))
  · intro h q hq hd
    by_contra! hqp
    rcases lt_or_eq_of_le hqp with hlt | heq
    · exact blocker_missing n p q hpn hp hq hlt hd (hbelow q hq hlt)
    · subst q
      have he : n - p + p = n := by omega
      exact h (he ▸ Nat.dvd_add hd (dvd_refl p))

/-- A prefix has no rough offset beyond 1 iff every prime in it divides n.
The strict cutoff ensures that every offset tested actually exists. -/
theorem prefix_trap_iff (n D : ℕ) (hDn : D < n) :
    (∀ d, 2 ≤ d → d ≤ D → ¬ survives (n - d) d) ↔
    (∀ p, p.Prime → p ≤ D → p ∣ n) := by
  constructor
  · intro ht p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hpD
      by_contra hn
      apply ht p hp.two_le hpD
      refine (prime_survives_iff_missing n p (by omega) hp ?_).mpr hn
      intro q hq hqp
      exact ih q hqp hq (by omega)
  · intro h d hd hdD hs
    have hp := Nat.minFac_prime (show d ≠ 1 by omega)
    have hpd : d.minFac ≤ d := Nat.minFac_le (by omega)
    have hdiv := Nat.dvd_sub (h _ hp (hpd.trans hdD)) (Nat.minFac_dvd d)
    exact (not_lt_of_ge hpd) (hs _ hp hdiv)

#print axioms blocker_missing
#print axioms prime_survives_iff_missing
#print axioms prefix_trap_iff


/-- Below the square of the first missing prime, every nontrivial survivor
is itself a prime offset. -/
theorem prime_of_survives_below_square (n q d : ℕ) (hd : 2 ≤ d)
    (hsq : d < q^2) (hbelow : ∀ p, p.Prime → p < q → p ∣ n)
    (hs : survives (n - d) d) : d.Prime := by
  by_contra hcomp
  have hp := Nat.minFac_prime (show d ≠ 1 by omega)
  have hle : d.minFac ≤ d := Nat.minFac_le (by omega)
  have hsmall : d.minFac < q := by
    by_contra! hge
    have hm : q ^ 2 ≤ d.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    exact (not_le_of_gt hsq) (hm.trans (Nat.minFac_sq_le_self (by omega) hcomp))
  exact (not_lt_of_ge hle)
    (hs _ hp (Nat.dvd_sub (hbelow _ hp hsmall) (Nat.minFac_dvd d)))

#print axioms prime_of_survives_below_square

/-- Every surviving rough offset clears every earlier translate, including the anchor. -/
theorem survives_coprime_prior (n d b : ℕ) (hb : b < d) (hd : d < n)
    (hs : survives (n - d) d) : Nat.Coprime (n - d) (n - b) := by
  change Nat.gcd (n - d) (n - b) = 1
  by_contra hneq
  let p := (Nat.gcd (n - d) (n - b)).minFac
  have hp : p.Prime := Nat.minFac_prime hneq
  have hpd : p ∣ Nat.gcd (n - d) (n - b) := Nat.minFac_dvd _
  have h₁ := hpd.trans (Nat.gcd_dvd_left (n - d) (n - b))
  have h₂ := hpd.trans (Nat.gcd_dvd_right (n - d) (n - b))
  have hsub : (n - b) - (n - d) = d - b := by omega
  have hdvd : p ∣ d - b := hsub ▸ Nat.dvd_sub h₂ h₁
  have hle := Nat.le_of_dvd (show 0 < d - b by omega) hdvd
  have hlt := hs p hp h₁
  omega

/-- A complete prime prefix kills every nontrivial offset by the anchor alone. -/
theorem prefix_trap_blocks_anchor (n D d : ℕ) (hd : 2 ≤ d) (hdD : d ≤ D)
    (h : ∀ p, p.Prime → p ≤ D → p ∣ n) : ¬ Nat.Coprime (n - d) n := by
  intro hc
  have hp := Nat.minFac_prime (show d ≠ 1 by omega)
  have hle : d.minFac ≤ d := Nat.minFac_le (by omega)
  have hn := h _ hp (hle.trans hdD)
  have hdvd := Nat.dvd_sub hn (Nat.minFac_dvd d)
  have hg := Nat.dvd_gcd hdvd hn
  change Nat.gcd (n - d) n = 1 at hc
  rw [hc] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)

#print axioms survives_coprime_prior
#print axioms prefix_trap_blocks_anchor

/-- The same completely empty prefix characterizes the anchored greedy sum,
not just its rough part. The recursion includes d=0, so the anchor is selected. -/
theorem greedy_prefix_trap_iff (n D : ℕ) (hDn : D < n) (chosen : ℕ → Prop)
    (rule : ∀ d, d < n → (chosen d ↔
      ∀ b, b < d → chosen b → Nat.Coprime (n - d) (n - b))) :
    (∀ d, 2 ≤ d → d ≤ D → ¬ chosen d) ↔
    (∀ p, p.Prime → p ≤ D → p ∣ n) := by
  constructor
  · intro ht
    apply (prefix_trap_iff n D hDn).mp
    intro d hd hdD hs
    exact ht d hd hdD ((rule d (by omega)).mpr
      (fun b hb _ => survives_coprime_prior n d b hb (by omega) hs))
  · intro ht d hd hdD hchosen
    have hzero : chosen 0 := (rule 0 (by omega)).mpr
      (fun b hb _ => by omega)
    have hc := (rule d (by omega)).mp hchosen 0 (by omega) hzero
    exact prefix_trap_blocks_anchor n D d hd hdD ht (by simpa using hc)

#print axioms greedy_prefix_trap_iff

end RoughDrop460
