module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace Erdos460.SvyableMechanism

/-!
# Erdős 460 Svyable mechanism — assembled finite reduction (conditional)

**Status: REDUCTION, not a resolution of Erdős 460.** No Palomar claim.

Context. PR #95 (written analytic candidate, not Lean) isolates the upper
range: for `L = ceil(exp(2W))`, `W = (log n)^(2/3) (log log n)^(2/3)`,
`F = floor(log n)`, `D = floor(sqrt (n-1))`, the selected weight on offsets
`[L, D]` equals the deep-rough sum `∑_{L≤a≤D, P⁻(n-a) > F*a} 1/a` up to an
error `O(1 / log log n)`, uniformly over pairwise-coprime selections. PR #101
(draft) reduces rough divergence to small offsets and certifies the exact
primorial kill length / next-prime escape.

This file does the joint step those two leave implicit, on the **same** `n`,
the **same** greedy set `A`, and the **same** parameters `L, F, D`:

* `joint_le_weight`: `lowerWeight n A L + deepWeight n L F D ≤ weight n A`
  for every greedy `A` (both conventions), every `L, D`, every `F ≥ 1`.
  Deep-rough marks are forced into `A` (`deepSet_subset_greedy`) and are
  disjoint from the lower part by offset range.
* `bounded_same_sequence` / `frequently_bounded_same_sequence`: if
  `weight n A ≤ C` then **both** parts are `≤ C` at that same `n`. A bounded
  subsequence must bound lower and deep-rough simultaneously on one
  sequence; there is no trade-off between them.
* `tendsto_weight_iff_joint_of_upper_error`: modulo an upper error term
  tending to `0` (exactly the shape PR #95 supplies in writing, with its
  specific `L, F, D`), full divergence is **equivalent** to joint
  lower+deep-rough divergence. The joint flip lemma is therefore exact,
  not merely sufficient, once the #95 error bound is available.
* Owner geometry (charge/budget): least-prime owners of selected marks are
  distinct (`owner_injective`); a lower proper owner is `< L` while a deep
  owner is `> F * a ≥ L` (`owner_gap`), so the two prime budgets are
  disjoint with a gap. A deep mark's owner `p` satisfies `a = n % p` and
  the cofactor `m / p = n / p` has all prime factors `≥ p`
  (`deep_owner_residue`): deep offsets are residues `n mod p` with
  `F * (n mod p) < p`, sieved on prime and cofactor simultaneously.
* Killed sub-routes, certified: deep **composite** mass above
  `sqrt n / F` is empty (`deep_composite_sq`: `(F*a)^2 < n`); the primorial
  escape floor `1 + 1/q` is bounded and `1/q → 0`
  (`primorial_joint_floor`, `escape_floor_tendsto_zero`); divergence of two
  nonnegative parts on *different* sequences does not combine
  (`separate_sequences_do_not_combine`). Excess / capped-share routes are
  not revived.

Definitions `Rough`, `roughSet`, `Admissible`, `Greedy`, `weight` are
verbatim copies of `Challenge.lean`; `next_prime_escape` is copied from the
PR #101 draft (`research/RoughL1Reduction.lean` on
`research/rough-l1-escape`) so this file is self-contained on main.

**Residual flip lemma (open):** with the #95 parameters, prove
`lowerWeight n (A n) (L n) + deepWeight n (L n) (F n) (D n) → ∞`
uniformly in `n` (equivalently: no sequence `n_k → ∞` with both parts
bounded at the same `n_k`), or exhibit such a bounded sequence. Neither
part alone, on its own sequence, decides this.
-/

/-- A number has no prime factor at most the cutoff (1 is always rough).
Verbatim copy of `Erdos460.Rough` in `Challenge.lean`. -/
def Rough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

/-- Translated integers `m = n - a` corresponding to the forced rough offsets.
Verbatim copy of `Erdos460.roughSet` in `Challenge.lean`. -/
noncomputable def roughSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter fun m ↦ Rough m (n - m)

/-- Pairwise coprime translated integers in `[1, n)`.
Verbatim copy of `Erdos460.Admissible` in `Challenge.lean`. -/
def Admissible (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Ico 1 n ∧ (A : Set ℕ).Pairwise Nat.Coprime

/-- Exact finite greedy rule in translated coordinates.
Verbatim copy of `Erdos460.Greedy` in `Challenge.lean`. -/
def Greedy (includeZero : Bool) (n : ℕ) (A : Finset ℕ) : Prop :=
  Admissible n A ∧
  (∀ m ∈ A, includeZero = true → Nat.Coprime m n) ∧
  ∀ m ∈ Finset.Ico 1 n, (includeZero = true → Nat.Coprime m n) →
    (∀ b ∈ A, m < b → Nat.Coprime m b) → m ∈ A

/-- Shifted reciprocal weight of the translated set.
Verbatim copy of `Erdos460.weight` in `Challenge.lean`. -/
noncomputable def weight (n : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ m ∈ A, 1 / ((n - m : ℕ) : ℝ)

/-- Deep-rough at strength `F`: no prime factor `≤ F * y` (`1` included).
With `y = n - m` this is `P⁻(m) > F * (n - m)`, the PR #95 remainder. -/
def DeepRough (F m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → F * y < p

/-- Deep-rough marks with offset in `[L, D]`. -/
noncomputable def deepSet (n L F D : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter fun m ↦
    L ≤ n - m ∧ n - m ≤ D ∧ DeepRough F m (n - m)

/-- Selected weight at offsets `< L` (the lower part, same `n`, same `A`). -/
noncomputable def lowerWeight (n : ℕ) (A : Finset ℕ) (L : ℕ) : ℝ :=
  weight n (A.filter fun m ↦ n - m < L)

/-- Deep-rough weight at offsets in `[L, D]` (no greedy input). -/
noncomputable def deepWeight (n L F D : ℕ) : ℝ :=
  weight n (deepSet n L F D)

/-- Rough sum `R(n)` (PR #101). -/
noncomputable def roughSum (n : ℕ) : ℝ := weight n (roughSet n)

/-- Forced small-offset weight `T(n)`: rough marks with `(n-m)^2 < n`
(PR #101). This is a sub-sum of every greedy weight, with no upper
hypothesis needed. -/
noncomputable def truncWeight (n : ℕ) : ℝ :=
  weight n ((roughSet n).filter fun m ↦ (n - m) ^ 2 < n)

/-- Joint lower+deep weight at one `n` (same sequence, PR #106). -/
noncomputable def jointWeight (n : ℕ) (A : Finset ℕ) (L F D : ℕ) : ℝ :=
  lowerWeight n A L + deepWeight n L F D

theorem weight_nonneg (n : ℕ) (A : Finset ℕ) : 0 ≤ weight n A := by
  unfold weight
  exact Finset.sum_nonneg fun m _ ↦ by positivity

theorem lowerWeight_nonneg (n : ℕ) (A : Finset ℕ) (L : ℕ) :
    0 ≤ lowerWeight n A L :=
  weight_nonneg n _

theorem deepWeight_nonneg (n L F D : ℕ) : 0 ≤ deepWeight n L F D :=
  weight_nonneg n _

/-- Deep-rough at strength `F ≥ 1` is rough. The hypothesis is sharp:
at `F = 0` every `m` is deep-rough, including non-rough ones. -/
theorem deepRough_rough {F m y : ℕ} (hF : 1 ≤ F) (h : DeepRough F m y) :
    Rough m y := by
  rcases h with h1 | h2
  · exact Or.inl h1
  · refine Or.inr fun p hp hpdvd ↦ ?_
    have hlt := h2 p hp hpdvd
    have hle : y ≤ F * y := Nat.le_mul_of_pos_left y hF
    omega

/-- Coprimality from prime avoidance. -/
theorem coprime_of_forall_prime_not_dvd {m k : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ m → ¬ p ∣ k) : Nat.Coprime m k := by
  by_contra hc
  obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hc
  exact h p hp (dvd_trans hpgcd (Nat.gcd_dvd_left m k))
    (dvd_trans hpgcd (Nat.gcd_dvd_right m k))

/-- Every rough mark is forced into every greedy set, both conventions. -/
theorem rough_mem_greedy {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) {m : ℕ} (hm : m ∈ Finset.Ico 1 n)
    (hr : Rough m (n - m)) : m ∈ A := by
  obtain ⟨hm1, hmn⟩ := Finset.mem_Ico.mp hm
  apply hG.2.2 m hm
  · intro _
    rcases hr with h1 | h2
    · rw [h1]; exact Nat.coprime_one_left n
    · apply coprime_of_forall_prime_not_dvd
      intro p hp hpm hpn
      have hlt := h2 p hp hpm
      have hpd : p ∣ n - m := Nat.dvd_sub hpn hpm
      have hple : p ≤ n - m := Nat.le_of_dvd (by omega) hpd
      omega
  · intro x hxA hmx
    rcases hr with h1 | h2
    · rw [h1]; exact Nat.coprime_one_left x
    · have hxIco := hG.1.1 hxA
      obtain ⟨_, hxn⟩ := Finset.mem_Ico.mp hxIco
      apply coprime_of_forall_prime_not_dvd
      intro p hp hpm hpx
      have hlt := h2 p hp hpm
      have hpd : p ∣ x - m := Nat.dvd_sub hpx hpm
      have hple : p ≤ x - m := Nat.le_of_dvd (by omega) hpd
      omega

/-- Deep-rough marks in `[L, D]` are forced into every greedy set. -/
theorem deepSet_subset_greedy {b : Bool} {n L F D : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hF : 1 ≤ F) : deepSet n L F D ⊆ A := by
  intro m hm
  classical
  unfold deepSet at hm
  rw [Finset.mem_filter] at hm
  exact rough_mem_greedy hG hm.1 (deepRough_rough hF hm.2.2.2)

/-- **Joint decomposition on the same sequence.** For every greedy `A`
(both conventions) and all `L, D`, `F ≥ 1`:
`lower + deep-rough ≤ weight`, at the same `n`. -/
theorem joint_le_weight {b : Bool} {n L F D : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hF : 1 ≤ F) :
    lowerWeight n A L + deepWeight n L F D ≤ weight n A := by
  classical
  have hdisj : Disjoint (A.filter fun m ↦ n - m < L) (deepSet n L F D) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_filter] at hm1
    unfold deepSet at hm2
    rw [Finset.mem_filter] at hm2
    omega
  have hunion : (A.filter fun m ↦ n - m < L) ∪ deepSet n L F D ⊆ A := by
    apply Finset.union_subset
    · exact Finset.filter_subset _ _
    · exact deepSet_subset_greedy hG hF
  unfold lowerWeight deepWeight weight
  rw [← Finset.sum_union hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hunion
    (fun m _ _ ↦ by positivity)

/-- **Same-witness boundedness.** If the full weight is `≤ C` at `n`, then
lower and deep-rough are both `≤ C` at that same `n`, same `A`, same
parameters. No trade-off between the parts is possible. -/
theorem bounded_same_sequence {b : Bool} {n L F D : ℕ} {A : Finset ℕ}
    {C : ℝ} (hG : Greedy b n A) (hF : 1 ≤ F)
    (hC : weight n A ≤ C) :
    lowerWeight n A L ≤ C ∧ deepWeight n L F D ≤ C := by
  have hj := joint_le_weight (L := L) (F := F) (D := D) hG hF
  constructor
  · linarith [deepWeight_nonneg n L F D]
  · linarith [lowerWeight_nonneg n A L]

/-- A frequently-bounded full weight forces both parts frequently bounded
**at the same witnesses** `n` (parameters may depend on `n`). -/
theorem frequently_bounded_same_sequence {b : Bool} {C : ℝ}
    {A : ℕ → Finset ℕ} {L F D : ℕ → ℕ}
    (hG : ∀ n, Greedy b n (A n)) (hF : ∀ n, 1 ≤ F n)
    (h : ∀ K : ℕ, ∃ n ≥ K, weight n (A n) ≤ C) :
    ∀ K : ℕ, ∃ n ≥ K,
      lowerWeight n (A n) (L n) ≤ C ∧ deepWeight n (L n) (F n) (D n) ≤ C := by
  intro K
  obtain ⟨n, hnK, hnC⟩ := h K
  exact ⟨n, hnK, bounded_same_sequence (hG n) (hF n) hnC⟩

/-- Joint divergence (same parameters at each `n`) implies full divergence. -/
theorem tendsto_weight_of_joint_tendsto {b : Bool}
    {A : ℕ → Finset ℕ} {L F D : ℕ → ℕ}
    (hG : ∀ n, Greedy b n (A n)) (hF : ∀ n, 1 ≤ F n)
    (h : Tendsto (fun n ↦ lowerWeight n (A n) (L n)
      + deepWeight n (L n) (F n) (D n)) atTop atTop) :
    Tendsto (fun n ↦ weight n (A n)) atTop atTop := by
  apply tendsto_atTop_mono _ h
  intro n
  exact joint_le_weight (hG n) (hF n)

/-- **Exact joint flip lemma, modulo a vanishing upper error.** If
`weight ≤ lower + deep + err` with `err → 0` (the shape PR #95 supplies in
writing for its specific `L, F, D`), then full divergence is equivalent to
joint lower+deep-rough divergence on the same sequence. -/
theorem tendsto_weight_iff_joint_of_upper_error {b : Bool}
    {A : ℕ → Finset ℕ} {L F D : ℕ → ℕ} {err : ℕ → ℝ}
    (hG : ∀ n, Greedy b n (A n)) (hF : ∀ n, 1 ≤ F n)
    (herr : Tendsto err atTop (𝓝 0))
    (hupper : ∀ n, weight n (A n)
      ≤ lowerWeight n (A n) (L n) + deepWeight n (L n) (F n) (D n) + err n) :
    Tendsto (fun n ↦ weight n (A n)) atTop atTop ↔
      Tendsto (fun n ↦ lowerWeight n (A n) (L n)
        + deepWeight n (L n) (F n) (D n)) atTop atTop := by
  constructor
  · intro hw
    have hsub : Tendsto (fun n ↦ weight n (A n) - err n) atTop atTop := by
      have h := hw.atTop_add herr.neg
      simpa [sub_eq_add_neg] using h
    apply tendsto_atTop_mono _ hsub
    intro n
    have := hupper n
    linarith
  · intro hj
    exact tendsto_weight_of_joint_tendsto hG hF hj

/-- Least-prime owners of distinct selected marks are distinct: the prime
budget is spent once. -/
theorem owner_injective {n : ℕ} {A : Finset ℕ} (hA : Admissible n A)
    {m₁ m₂ : ℕ} (h₁ : m₁ ∈ A) (_h₂ : m₂ ∈ A)
    (hm₁ : 1 < m₁) (_hm₂ : 1 < m₂) (hne : m₁ ≠ m₂) :
    Nat.minFac m₁ ≠ Nat.minFac m₂ := by
  intro heq
  have hcop : Nat.Coprime m₁ m₂ :=
    hA.2 (Finset.mem_coe.mpr h₁) (Finset.mem_coe.mpr _h₂) hne
  have hp : (Nat.minFac m₁).Prime := Nat.minFac_prime (by omega)
  have hdvd : Nat.minFac m₁ ∣ Nat.gcd m₁ m₂ :=
    Nat.dvd_gcd (Nat.minFac_dvd m₁) (heq ▸ Nat.minFac_dvd m₂)
  rw [hcop] at hdvd
  exact hp.not_dvd_one hdvd

/-- **Owner gap.** A lower proper owner (`P⁻(m₁) ≤ n - m₁ < L`) and a deep
owner (`P⁻(m₂) > F * (n - m₂) ≥ L`) lie on opposite sides of `L`: the
lower-proper and deep prime budgets are disjoint, with room to spare. -/
theorem owner_gap {n L F D : ℕ} (hF : 1 ≤ F)
    {m₁ m₂ : ℕ} (hproper : Nat.minFac m₁ ≤ n - m₁) (hlower : n - m₁ < L)
    (hm₂ : m₂ ∈ deepSet n L F D) (hm₂1 : 1 < m₂) :
    Nat.minFac m₁ < L ∧ L ≤ F * (n - m₂) ∧ F * (n - m₂) < Nat.minFac m₂ := by
  classical
  unfold deepSet at hm₂
  rw [Finset.mem_filter] at hm₂
  obtain ⟨hL, -, hdeep⟩ := hm₂.2
  have hlt : F * (n - m₂) < Nat.minFac m₂ := by
    rcases hdeep with h1 | h2
    · omega
    · exact h2 _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m₂)
  have hle : n - m₂ ≤ F * (n - m₂) := Nat.le_mul_of_pos_left _ hF
  exact ⟨by omega, by omega, hlt⟩

/-- **Deep-owner residue form.** For a deep mark `m > 1` with owner
`p = P⁻(m)` and offset `a = n - m`: `F * a < p`, the offset is exactly the
residue `a = n % p`, `m = p * (n / p)`, and every prime factor of the
cofactor `m / p` is `≥ p`. Deep offsets are residues `n mod p` sieved on
prime and cofactor simultaneously. -/
theorem deep_owner_residue {F m n : ℕ} (hF : 1 ≤ F) (hm : 1 < m)
    (hmn : m < n) (hdeep : DeepRough F m (n - m)) :
    F * (n - m) < Nat.minFac m ∧ n % Nat.minFac m = n - m ∧
      m = Nat.minFac m * (n / Nat.minFac m) ∧
      ∀ q : ℕ, q.Prime → q ∣ m / Nat.minFac m → Nat.minFac m ≤ q := by
  set p := Nat.minFac m with hp_def
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ m := Nat.minFac_dvd m
  have hlt : F * (n - m) < p := by
    rcases hdeep with h1 | h2
    · omega
    · exact h2 p hp hpdvd
  have ha : n - m < p := by
    have hle : n - m ≤ F * (n - m) := Nat.le_mul_of_pos_left _ hF
    omega
  obtain ⟨k, hk⟩ : ∃ k, m = p * k := hpdvd
  have hn_eq : n = p * k + (n - m) := by omega
  have hmod : n % p = n - m := by
    conv_lhs => rw [hn_eq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  have hdiv : n / p = k := by
    conv_lhs => rw [hn_eq]
    rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt ha, add_zero]
  refine ⟨hlt, hmod, by rw [hdiv]; exact hk, fun q hq hqdvd ↦ ?_⟩
  have hqm : q ∣ m :=
    dvd_trans hqdvd (Nat.div_dvd_of_dvd ⟨k, hk⟩)
  exact Nat.minFac_le_of_dvd hq.two_le hqm

/-- A composite `m > 1` has `P⁻(m)^2 ≤ m`. -/
theorem minFac_sq_le_of_not_prime {m : ℕ} (hm : 1 < m) (hcomp : ¬ m.Prime) :
    (Nat.minFac m) ^ 2 ≤ m := by
  have hpp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
  obtain ⟨k, hk⟩ := Nat.minFac_dvd m
  have hk1 : k ≠ 1 := by
    rintro rfl
    apply hcomp
    rw [hk, mul_one]
    exact hpp
  have hk2 : 2 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · simp [h0] at hk; omega
    · omega
  have hq : (Nat.minFac k).Prime := Nat.minFac_prime (by omega)
  have hkm : Nat.minFac k ∣ m := by
    have h := dvd_mul_of_dvd_left (Nat.minFac_dvd k) (Nat.minFac m)
    rwa [mul_comm, ← hk] at h
  have hpq : Nat.minFac m ≤ Nat.minFac k :=
    Nat.minFac_le_of_dvd hq.two_le hkm
  have hkq : Nat.minFac k ≤ k := Nat.le_of_dvd (by omega) (Nat.minFac_dvd k)
  calc (Nat.minFac m) ^ 2 = Nat.minFac m * Nat.minFac m := by ring
    _ ≤ Nat.minFac m * k := Nat.mul_le_mul_left _ (le_trans hpq hkq)
    _ = m := hk.symm

/-- **Deep composite mass above `sqrt n / F` is empty** (killed sub-route):
a deep composite mark satisfies `(F * a)^2 < n`. Beyond that range deep
marks are prime (or `1`). -/
theorem deep_composite_sq {F m n : ℕ} (hm : 1 < m) (hmn : m < n)
    (hcomp : ¬ m.Prime) (hdeep : DeepRough F m (n - m)) :
    (F * (n - m)) ^ 2 < n := by
  have hlt : F * (n - m) < Nat.minFac m := by
    rcases hdeep with h1 | h2
    · omega
    · exact h2 _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)
  have hsq := minFac_sq_le_of_not_prime hm hcomp
  have h1 : (F * (n - m)) ^ 2 < (Nat.minFac m) ^ 2 :=
    pow_lt_pow_left₀ hlt (Nat.zero_le _) (by norm_num)
  omega

/-- **Hole witness.** A non-deep mark `m > 1` has a prime divisor
`p ≤ F * a`: every hole in the deep range is witnessed by a small prime
dividing `n - a`, i.e. `a ≡ n (mod p)`. -/
theorem hole_witness {F m a : ℕ} (_hm : 1 < m)
    (h : ¬ DeepRough F m a) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ F * a := by
  unfold DeepRough at h
  push Not at h
  obtain ⟨-, p, hp, hpm, hple⟩ := h
  exact ⟨p, hp, hpm, hple⟩

/-- Next-prime escape (copied from PR #101 draft): if every prime `< q`
divides `n`, `q` is prime and `q ∤ n`, then offset `q` is rough. -/
theorem next_prime_escape {q n : ℕ} (hq : q.Prime)
    (hdiv : ∀ p : ℕ, p.Prime → p < q → p ∣ n) (hqn : ¬ q ∣ n)
    (hqn2 : q < n) (hne : n - q ≠ 1) :
    Rough (n - q) q := by
  right
  intro p hp hpdvd
  by_contra hle
  have hple : p ≤ q := Nat.le_of_not_lt hle
  rcases lt_or_eq_of_le hple with hlt | heq
  · have hpn : p ∣ n := hdiv p hp hlt
    have hpq : p ∣ q := by
      have h := Nat.dvd_sub hpn hpdvd
      rwa [Nat.sub_sub_self (le_of_lt hqn2)] at h
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega
  · subst heq
    apply hqn
    have h := Nat.dvd_add hpdvd (dvd_refl _)
    rwa [Nat.sub_add_cancel (le_of_lt hqn2)] at h

/-- **Primorial joint floor.** Under the escape hypotheses with `q < L`,
the joint lower+deep sum at the same `n` is at least `1 + 1/q` (offsets
`1` and `q`, both forced and both lower). This is a floor, not divergence:
see `escape_floor_tendsto_zero`. -/
theorem primorial_joint_floor {b : Bool} {q n L F D : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hq : q.Prime)
    (hdiv : ∀ p : ℕ, p.Prime → p < q → p ∣ n) (hqn : ¬ q ∣ n)
    (hqn2 : q < n) (hne : n - q ≠ 1) (hL1 : 1 < L) (hqL : q < L) :
    1 + 1 / (q : ℝ) ≤ lowerWeight n A L + deepWeight n L F D := by
  classical
  have hn3 : 3 ≤ n := by
    have := hq.two_le
    omega
  have hmem1 : n - 1 ∈ A := by
    apply rough_mem_greedy hG
    · rw [Finset.mem_Ico]; omega
    · right
      intro p hp _
      have := hp.two_le
      omega
  have hmemq : n - q ∈ A := by
    have hr := next_prime_escape hq hdiv hqn hqn2 hne
    have hmem : n - q ∈ Finset.Ico 1 n := by
      rw [Finset.mem_Ico]
      have := hq.two_le
      omega
    have hrough : Rough (n - q) (n - (n - q)) := by
      rwa [Nat.sub_sub_self (le_of_lt hqn2)]
    exact rough_mem_greedy hG hmem hrough
  have hpair : ({n - 1, n - q} : Finset ℕ)
      ⊆ A.filter (fun m ↦ n - m < L) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter]
    rcases hx with rfl | rfl
    · exact ⟨hmem1, by omega⟩
    · refine ⟨hmemq, ?_⟩
      rw [Nat.sub_sub_self (le_of_lt hqn2)]
      exact hqL
  have hne' : n - 1 ≠ n - q := by
    have := hq.two_le
    omega
  have hsum : (1 : ℝ) + 1 / (q : ℝ) ≤ lowerWeight n A L := by
    unfold lowerWeight weight
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
      (f := fun m ↦ (1 : ℝ) / ((n - m : ℕ) : ℝ))
      (fun m _ _ ↦ by positivity)
    rw [Finset.sum_pair hne'] at hle
    have e1 : ((n - (n - 1) : ℕ) : ℝ) = 1 := by
      norm_num [Nat.sub_sub_self (show 1 ≤ n by omega)]
    have eq : ((n - (n - q) : ℕ) : ℝ) = q := by
      rw [Nat.sub_sub_self (le_of_lt hqn2)]
    rw [e1, eq] at hle
    simpa using hle
  linarith [deepWeight_nonneg n L F D]

/-- The escape floor `1/q` tends to `0`: the primorial floor alone can
never give joint divergence (killed sub-route). -/
theorem escape_floor_tendsto_zero :
    Tendsto (fun q : ℕ ↦ 1 / (q : ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

/-- **Separate sequences do not combine** (killed sub-route, abstract):
two nonnegative parts can each be arbitrarily large somewhere, yet their
sum is `0` arbitrarily far out. Divergence of lower on one sequence and
deep-rough on another therefore decides nothing; the joint statement must
be at the same `n`. -/
theorem separate_sequences_do_not_combine :
    ∃ f g : ℕ → ℝ,
      (∀ K : ℕ, ∃ n ≥ K, (K : ℝ) ≤ f n) ∧
      (∀ K : ℕ, ∃ n ≥ K, (K : ℝ) ≤ g n) ∧
      (∀ K : ℕ, ∃ n ≥ K, f n + g n ≤ 0) := by
  refine ⟨fun n ↦ if n % 3 = 0 then n else 0,
    fun n ↦ if n % 3 = 1 then n else 0, ?_, ?_, ?_⟩
  · intro K
    refine ⟨3 * K, by omega, ?_⟩
    have hmod : (3 * K) % 3 = 0 := by omega
    simp only [hmod, ite_true]
    push_cast
    have : (K : ℝ) ≤ 3 * K := by
      have hK : (0 : ℝ) ≤ K := by positivity
      linarith
    exact this
  · intro K
    refine ⟨3 * K + 1, by omega, ?_⟩
    have hmod : (3 * K + 1) % 3 = 1 := by omega
    simp only [hmod, ite_true]
    push_cast
    have hK : (0 : ℝ) ≤ K := by positivity
    linarith
  · intro K
    refine ⟨3 * K + 2, by omega, ?_⟩
    have hmod0 : (3 * K + 2) % 3 ≠ 0 := by omega
    have hmod1 : (3 * K + 2) % 3 ≠ 1 := by omega
    simp only [hmod0, hmod1, ite_false]
    norm_num

/-! ## Forced `T`, primorial kill, deep tradeoff (PR #101 / #107 cores) -/

theorem roughSet_subset_greedy {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) : roughSet n ⊆ A := by
  intro m hm
  classical
  unfold roughSet at hm
  rw [Finset.mem_filter] at hm
  exact rough_mem_greedy hG hm.1 hm.2

theorem trunc_le_rough (n : ℕ) : truncWeight n ≤ roughSum n := by
  unfold truncWeight roughSum weight
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun m _ _ ↦ by positivity)

theorem rough_le_weight {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) : roughSum n ≤ weight n A := by
  unfold roughSum weight
  exact Finset.sum_le_sum_of_subset_of_nonneg (roughSet_subset_greedy hG)
    (fun m _ _ ↦ by positivity)

theorem trunc_le_weight {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) : truncWeight n ≤ weight n A :=
  le_trans (trunc_le_rough n) (rough_le_weight hG)

theorem truncWeight_nonneg (n : ℕ) : 0 ≤ truncWeight n := weight_nonneg n _

/-- Primorial kill (PR #101): primes `≤ D` dividing `n` kill offsets
`1 < d ≤ D`. -/
theorem primorial_kill {D d n : ℕ} (hdiv : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ n)
    (hd1 : 1 < d) (hdD : d ≤ D) (_hdn : d < n) (hne : n - d ≠ 1) :
    ¬ Rough (n - d) d := by
  intro hr
  rcases hr with h1 | h2
  · exact hne h1
  · have hpp : (Nat.minFac d).Prime := Nat.minFac_prime (by omega : d ≠ 1)
    have hpd : Nat.minFac d ∣ d := Nat.minFac_dvd d
    have hple : Nat.minFac d ≤ d := Nat.le_of_dvd (by omega) hpd
    have hpn : Nat.minFac d ∣ n := hdiv _ hpp (le_trans hple hdD)
    have hpsub : Nat.minFac d ∣ n - d := Nat.dvd_sub hpn hpd
    have hlt := h2 _ hpp hpsub
    omega

/-- Exact kill length: killed exactly for `2 ≤ d < q`, rough at `q`. -/
theorem kill_length_exact {q n : ℕ} (hq : q.Prime)
    (hdiv : ∀ p : ℕ, p.Prime → p < q → p ∣ n) (hqn : ¬ q ∣ n)
    (hqn2 : q < n) (hne : n - q ≠ 1) :
    (∀ d : ℕ, 2 ≤ d → d < q → ¬ Rough (n - d) d) ∧ Rough (n - q) q := by
  refine ⟨fun d hd2 hdq ↦ primorial_kill (D := q - 1)
    (fun p hp hpq => hdiv p hp (by omega)) (by omega) (by omega)
    (by omega) (by omega), next_prime_escape hq hdiv hqn hqn2 hne⟩

/-- Escaped offset floors `T`: `q^2 < n ⇒ 1/q ≤ T(n)` (floor, not divergence). -/
theorem truncWeight_ge_escape {q n : ℕ} (hq : q.Prime)
    (hdiv : ∀ p : ℕ, p.Prime → p < q → p ∣ n) (hqn : ¬ q ∣ n)
    (hqn2 : q < n) (hne : n - q ≠ 1) (hsq : q ^ 2 < n) :
    1 / (q : ℝ) ≤ truncWeight n := by
  have hrough : Rough (n - q) q := next_prime_escape hq hdiv hqn hqn2 hne
  have hmem : n - q ∈ (roughSet n).filter (fun m ↦ (n - m) ^ 2 < n) := by
    rw [Finset.mem_filter]
    constructor
    · classical
      unfold roughSet
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Nat.sub_pos_of_lt hqn2, Nat.sub_lt (by omega) hq.pos⟩, ?_⟩
      rwa [Nat.sub_sub_self (le_of_lt hqn2)]
    · rw [Nat.sub_sub_self (le_of_lt hqn2)]; exact hsq
  unfold truncWeight weight
  have hterm : (1 : ℝ) / ((n - (n - q) : ℕ) : ℝ) = 1 / (q : ℝ) := by
    rw [Nat.sub_sub_self (le_of_lt hqn2)]
  rw [← hterm]
  exact Finset.single_le_sum (f := fun m => (1 : ℝ) / ((n - m : ℕ) : ℝ))
    (fun m _ => by positivity) hmem

theorem kill_length_30030 :
    (∀ d : ℕ, 2 ≤ d → d < 17 → ¬ Rough (30030 - d) d) ∧
    Rough (30030 - 17) 17 ∧ 1 / (17 : ℝ) ≤ truncWeight 30030 := by
  have hdiv : ∀ p : ℕ, p.Prime → p < 17 → p ∣ 30030 := by
    intro p hp hp17
    have hp2 := hp.two_le
    interval_cases p <;> first | (exfalso; exact absurd hp (by decide)) | norm_num
  obtain ⟨h1, h2⟩ := kill_length_exact (by norm_num) hdiv (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨h1, h2, truncWeight_ge_escape (by norm_num) hdiv (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)⟩

/-- Deep tradeoff (PR #107 core, in this notation): a mark in the deep
window is either deep-rough (forced, pays `1/a`) or has a prime witness
`p ≤ F*a` dividing it. No fourth way. -/
theorem deep_or_hole {n L F D m : ℕ} (hm : m ∈ Finset.Ico 1 n)
    (hL : L ≤ n - m) (hD : n - m ≤ D) (hm1 : 1 < m) :
    m ∈ deepSet n L F D ∨ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ F * (n - m) := by
  classical
  by_cases hd : DeepRough F m (n - m)
  · left
    unfold deepSet
    exact Finset.mem_filter.mpr ⟨hm, hL, hD, hd⟩
  · exact Or.inr (hole_witness hm1 hd)

/-! ## Named analytic hypotheses (explicit, unproved) and assembly

Labels: everything above is PURE Lean. The three `def`s below are
**named hypotheses, not axioms and not proved**: `UpperDeepError` is the
PR #95 written analytic shape (Suzuki + two upper sieves, outside Lean);
`JointDivergence` / `TruncDivergence` are the open flip lemmas.
`svyable_mechanism_assembly` is therefore CONDITIONAL. It does not prove
Erdős 460. -/

/-- Full pointwise divergence for a greedy family (the 460 direction). -/
def FullDivergence (_b : Bool) (A : ℕ → Finset ℕ) : Prop :=
  Tendsto (fun n ↦ weight n (A n)) atTop atTop

/-- OPEN flip lemma A: joint lower+deep divergence on the same sequence. -/
def JointDivergence (A : ℕ → Finset ℕ) (L F D : ℕ → ℕ) : Prop :=
  Tendsto (fun n ↦ jointWeight n (A n) (L n) (F n) (D n)) atTop atTop

/-- OPEN flip lemma B (stronger, sufficient alone): `T(n) → ∞`. -/
def TruncDivergence : Prop := Tendsto truncWeight atTop atTop

/-- WRITTEN-ONLY analytic input (PR #95 shape): vanishing upper error
above lower+deep, same `n`, same parameters. Not formalized here. -/
def UpperDeepError (A : ℕ → Finset ℕ) (L F D : ℕ → ℕ) : Prop :=
  ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n,
    weight n (A n) ≤ jointWeight n (A n) (L n) (F n) (D n) + err n

/-- **Assembled Svyable mechanism (conditional).** For any greedy family
(both conventions) and parameters `F n ≥ 1`:
1. finite, same `n`: `lower + deep ≤ weight` and `T(n) ≤ weight`;
2. `T → ∞` alone implies full divergence (no upper input);
3. joint divergence alone implies full divergence (no upper input);
4. modulo `UpperDeepError`, full divergence ⟺ joint divergence
   (the flip lemma is exact, not merely sufficient);
5. any frequently-bounded full weight bounds lower, deep and `T`
   simultaneously at the same witnesses.
Residual gap: prove `JointDivergence` (equivalently, under
`UpperDeepError`, refute a same-sequence bounded subsequence), or the
stronger `TruncDivergence`; and formalize `UpperDeepError` for the
PR #95 parameters. Neither is proved here. -/
theorem svyable_mechanism_assembly {b : Bool}
    {A : ℕ → Finset ℕ} {L F D : ℕ → ℕ}
    (hG : ∀ n, Greedy b n (A n)) (hF : ∀ n, 1 ≤ F n) :
    (∀ n, jointWeight n (A n) (L n) (F n) (D n) ≤ weight n (A n)
      ∧ truncWeight n ≤ weight n (A n)) ∧
    (TruncDivergence → FullDivergence b A) ∧
    (JointDivergence A L F D → FullDivergence b A) ∧
    (UpperDeepError A L F D →
      (FullDivergence b A ↔ JointDivergence A L F D)) ∧
    (∀ C : ℝ, (∀ K : ℕ, ∃ n ≥ K, weight n (A n) ≤ C) →
      ∀ K : ℕ, ∃ n ≥ K, lowerWeight n (A n) (L n) ≤ C
        ∧ deepWeight n (L n) (F n) (D n) ≤ C ∧ truncWeight n ≤ C) := by
  refine ⟨fun n ↦ ⟨joint_le_weight (hG n) (hF n), trunc_le_weight (hG n)⟩,
    ?_, ?_, ?_, ?_⟩
  · intro hT
    exact tendsto_atTop_mono (fun n ↦ trunc_le_weight (hG n)) hT
  · intro hJ
    exact tendsto_weight_of_joint_tendsto hG hF hJ
  · rintro ⟨err, herr, hupper⟩
    exact tendsto_weight_iff_joint_of_upper_error hG hF herr hupper
  · intro C hC K
    obtain ⟨n, hnK, hnC⟩ := hC K
    obtain ⟨hlo, hdeep⟩ := bounded_same_sequence (hG n) (hF n) hnC
    exact ⟨n, hnK, hlo, hdeep, le_trans (trunc_le_weight (hG n)) hnC⟩

/-- Corollary form: the two named inputs together give full divergence.
Still conditional — neither input is proved in this file. -/
theorem fullDivergence_of_upper_and_joint {b : Bool}
    {A : ℕ → Finset ℕ} {L F D : ℕ → ℕ}
    (hG : ∀ n, Greedy b n (A n)) (hF : ∀ n, 1 ≤ F n)
    (hU : UpperDeepError A L F D) (hJ : JointDivergence A L F D) :
    FullDivergence b A :=
  ((svyable_mechanism_assembly hG hF).2.2.2.1 hU).mpr hJ


end Erdos460.SvyableMechanism

#print axioms Erdos460.SvyableMechanism.weight_nonneg
#print axioms Erdos460.SvyableMechanism.lowerWeight_nonneg
#print axioms Erdos460.SvyableMechanism.deepWeight_nonneg
#print axioms Erdos460.SvyableMechanism.deepRough_rough
#print axioms Erdos460.SvyableMechanism.coprime_of_forall_prime_not_dvd
#print axioms Erdos460.SvyableMechanism.rough_mem_greedy
#print axioms Erdos460.SvyableMechanism.deepSet_subset_greedy
#print axioms Erdos460.SvyableMechanism.joint_le_weight
#print axioms Erdos460.SvyableMechanism.bounded_same_sequence
#print axioms Erdos460.SvyableMechanism.frequently_bounded_same_sequence
#print axioms Erdos460.SvyableMechanism.tendsto_weight_of_joint_tendsto
#print axioms Erdos460.SvyableMechanism.tendsto_weight_iff_joint_of_upper_error
#print axioms Erdos460.SvyableMechanism.owner_injective
#print axioms Erdos460.SvyableMechanism.owner_gap
#print axioms Erdos460.SvyableMechanism.deep_owner_residue
#print axioms Erdos460.SvyableMechanism.minFac_sq_le_of_not_prime
#print axioms Erdos460.SvyableMechanism.deep_composite_sq
#print axioms Erdos460.SvyableMechanism.hole_witness
#print axioms Erdos460.SvyableMechanism.next_prime_escape
#print axioms Erdos460.SvyableMechanism.primorial_joint_floor
#print axioms Erdos460.SvyableMechanism.escape_floor_tendsto_zero
#print axioms Erdos460.SvyableMechanism.separate_sequences_do_not_combine
#print axioms Erdos460.SvyableMechanism.roughSet_subset_greedy
#print axioms Erdos460.SvyableMechanism.trunc_le_rough
#print axioms Erdos460.SvyableMechanism.rough_le_weight
#print axioms Erdos460.SvyableMechanism.trunc_le_weight
#print axioms Erdos460.SvyableMechanism.truncWeight_nonneg
#print axioms Erdos460.SvyableMechanism.primorial_kill
#print axioms Erdos460.SvyableMechanism.kill_length_exact
#print axioms Erdos460.SvyableMechanism.truncWeight_ge_escape
#print axioms Erdos460.SvyableMechanism.kill_length_30030
#print axioms Erdos460.SvyableMechanism.deep_or_hole
#print axioms Erdos460.SvyableMechanism.svyable_mechanism_assembly
#print axioms Erdos460.SvyableMechanism.fullDivergence_of_upper_and_joint
