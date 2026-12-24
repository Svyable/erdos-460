/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
import RoughDensityOne
import RoughTail460

/-!
# Erdős 460(iii): the opposite jaw below `n^(13/25)`

Exact labels.  This file does **not** decide Erdős 460(iii), does not
construct a drought and does not prove a uniform short-offset mass.  It
pins both jaws on the verbatim Formal Conjectures function
`FCReference.Erdos460.roughSum true`, proves their in-package consumers,
and proves the falsifier that rules out the wheel route to a drought.

All offsets here are `a < n^(13/25)` (the lane boundary `0.52`).  The range
at or above `n^0.52` (remote prime averaging, the exact split) is not
touched; it enters only through the already-merged uniform tail bound
`FCReference.Erdos460.RoughTail.roughSum_le_lowRoughSum_add`
(Brun–Titchmarsh via `PrimeNumberTheoremAnd.BrunTitchmarsh`).

* `shortMass n`: the selected rough reciprocal mass over `a < n^(13/25)`,
  the permanent offset `1` included.
* `ShortDrought s`: one strictly increasing endpoint sequence, eventually
  divisible by `m!` for every fixed `m`, with short mass `≤ s` throughout.
* `UniformShortMass δ`: eventually `1 + δ ≤ shortMass n`.

Consumers proved here: `roughSum_ge_of_uniform` (mass jaw raises the
pointwise floor), `not_iii_of_drought` (any drought refutes (iii)),
`jaws_exclusive`.

Falsifier proved here: `wheelDroughtCount_density_zero` and
`wheel_drought_relative_zero`.  For every fixed wheel `n ≡ r (mod Q)` and
every level `s`, the endpoints with short mass `≤ s` are a vanishing
proportion of the wheel.  So no positive fraction of any fixed wheel is a
drought: a drought sequence, if one exists, is invisible to every fixed
modulus.  This uses the merged density-one theorem
`RoughDensityOne460.roughSum_lowCount_density_zero`.

Wall pieces proved here: `factorial_dvd_kills` and `growing_prefix_drought`
(divisibility kills every offset in `[2, y]` with `y ≥ log₄ n`, the
classical primorial kill, and nothing beyond `y` is killed by divisibility
alone: `divisible_rough_iff`), and `top_band_rough_iff_prime`
(for `√n ≤ a` and `2a < n`, roughness is exactly primality of `n - a`, so the
mass jaw on the top short band is a prime count in intervals of length
`n^0.52`).
-/

open Filter Finset
open scoped Topology

namespace OppositeJaw460

/-- The lane exponent `13/25 = 0.52`. -/
noncomputable def shortExp : ℝ := 13 / 25

theorem shortExp_pos : 0 < shortExp := by
  unfold shortExp
  norm_num

/-- Short mass: the selected rough reciprocal sum over offsets `a < n^(13/25)`,
with the permanent offset `1` included. -/
noncomputable def shortMass (n : ℕ) : ℝ :=
  FCReference.Erdos460.RoughTail.lowRoughSum true shortExp n

/-- The uniform long-range constant at exponent `13/25` (merged tail lemma). -/
noncomputable def longConst : ℝ :=
  FCReference.Erdos460.RoughTail.tailConst shortExp

theorem shortMass_le_roughSum (n : ℕ) :
    shortMass n ≤ FCReference.Erdos460.roughSum true n :=
  FCReference.Erdos460.RoughTail.lowRoughSum_le_roughSum true shortExp n

theorem roughSum_le_shortMass_add :
    ∀ᶠ n : ℕ in atTop,
      FCReference.Erdos460.roughSum true n ≤ shortMass n + longConst :=
  FCReference.Erdos460.RoughTail.roughSum_le_lowRoughSum_add true shortExp_pos

/-! ## The two jaws, stated exactly -/

/-- **Drought jaw.** One strictly increasing endpoint sequence, eventually
divisible by `m!` for each fixed `m` (hence by every fixed prime), whose short
mass stays at most `s`. -/
def ShortDrought (s : ℝ) : Prop :=
  ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ m : ℕ, ∀ᶠ k in atTop, m.factorial ∣ u k) ∧
    ∀ k, shortMass (u k) ≤ s

/-- The growing drought that sharpness of a prime floor needs: short mass
tending to the permanent anchor. -/
def GrowingDrought : Prop :=
  ∀ ε : ℝ, 0 < ε → ShortDrought (1 + ε)

/-- **Mass jaw.** Uniform short mass `δ` beyond the permanent offset `1`. -/
def UniformShortMass (δ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, 1 + δ ≤ shortMass n

/-! ## Consumers -/

/-- Smallest in-package consumer of the mass jaw: the same eventual floor holds
for the full FC rough sum. -/
theorem roughSum_ge_of_uniform {δ : ℝ} (h : UniformShortMass δ) :
    ∀ᶠ n : ℕ in atTop, 1 + δ ≤ FCReference.Erdos460.roughSum true n :=
  h.mono fun n hn => hn.trans (shortMass_le_roughSum n)

/-- Smallest in-package consumer of the drought jaw: any drought, at any level,
refutes FC part (iii). -/
theorem not_iii_of_drought {s : ℝ} (h : ShortDrought s) :
    ¬ Tendsto (FCReference.Erdos460.roughSum true) atTop atTop := by
  obtain ⟨u, hu, -, hs⟩ := h
  intro hT
  have hu' : Tendsto u atTop atTop := hu.tendsto_atTop
  have h1 : ∀ᶠ k in atTop,
      s + longConst + 1 ≤ FCReference.Erdos460.roughSum true (u k) :=
    hu'.eventually (hT.eventually_ge_atTop (s + longConst + 1))
  have h2 : ∀ᶠ k in atTop,
      FCReference.Erdos460.roughSum true (u k) ≤ shortMass (u k) + longConst :=
    hu'.eventually roughSum_le_shortMass_add
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  have hk3 := hs k
  linarith

/-- The jaws exclude each other below their gap. -/
theorem jaws_exclusive {δ s : ℝ} (hU : UniformShortMass δ) (hD : ShortDrought s) :
    1 + δ ≤ s := by
  obtain ⟨u, hu, -, hs⟩ := hD
  obtain ⟨k, hk⟩ := (hu.tendsto_atTop.eventually hU).exists
  exact hk.trans (hs k)

/-! ## Falsifier: no fixed wheel carries a positive fraction of droughts -/

/-- Endpoints `n < N` in the wheel `n ≡ r (mod Q)` with short mass at most `s`. -/
noncomputable def wheelDroughtCount (Q r : ℕ) (s : ℝ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => n % Q = r ∧ shortMass n ≤ s).card

/-- Endpoints `n < N` in the wheel `n ≡ r (mod Q)`. -/
def wheelCount (Q r N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => n % Q = r).card

/-- Drought endpoints of any fixed wheel have natural density zero. -/
theorem wheelDroughtCount_density_zero (Q r : ℕ) (s : ℝ) :
    Tendsto (fun N : ℕ => (wheelDroughtCount Q r s N : ℝ) / N) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp roughSum_le_shortMass_add
  have hlow := RoughDensityOne460.roughSum_lowCount_density_zero (s + longConst)
  have hbound : ∀ N : ℕ, (wheelDroughtCount Q r s N : ℝ) ≤
      (Erdos460.DensityOne.lowCount (FCReference.Erdos460.roughSum true)
        (s + longConst) N : ℝ) + M := by
    intro N
    have hnat : wheelDroughtCount Q r s N ≤
        Erdos460.DensityOne.lowCount (FCReference.Erdos460.roughSum true)
          (s + longConst) N + M := by
      unfold wheelDroughtCount Erdos460.DensityOne.lowCount
      calc _ ≤ (((Finset.range N).filter fun n =>
                FCReference.Erdos460.roughSum true n ≤ s + longConst) ∪
              Finset.range M).card := by
            apply Finset.card_le_card
            intro n hn
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range] at hn ⊢
            by_cases hnM : n < M
            · exact Or.inr hnM
            · refine Or.inl ⟨hn.1, ?_⟩
              have h := hM n (by omega)
              linarith [hn.2.2]
        _ ≤ ((Finset.range N).filter fun n =>
                FCReference.Erdos460.roughSum true n ≤ s + longConst).card +
              (Finset.range M).card := Finset.card_union_le _ _
        _ = _ := by rw [Finset.card_range]
    exact_mod_cast hnat
  have hlim : Tendsto (fun N : ℕ =>
      (Erdos460.DensityOne.lowCount (FCReference.Erdos460.roughSum true)
        (s + longConst) N : ℝ) / N + (M : ℝ) / N) atTop (𝓝 0) := by
    simpa only [add_zero] using hlow.add (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ))
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) hlim
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hbound N) (Nat.cast_nonneg N)

/-- A wheel below `N` has at least `⌊N/Q⌋` members. -/
theorem wheelCount_ge (Q r N : ℕ) (hQ : 0 < Q) (hr : r < Q) :
    N / Q ≤ wheelCount Q r N := by
  unfold wheelCount
  let e : ℕ ↪ ℕ := ⟨fun k => r + Q * k, fun a b h =>
    Nat.eq_of_mul_eq_mul_left hQ (Nat.add_left_cancel h)⟩
  have hsub : (Finset.range (N / Q)).map e ⊆
      (Finset.range N).filter fun n => n % Q = r := by
    intro x hx
    simp only [Finset.mem_map, Finset.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_range]
    show r + Q * k < N ∧ (r + Q * k) % Q = r
    constructor
    · have h1 : Q * (k + 1) ≤ N :=
        (Nat.mul_le_mul_left Q (Nat.succ_le_of_lt hk)).trans (Nat.mul_div_le N Q)
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  calc N / Q = ((Finset.range (N / Q)).map e).card := by
        rw [Finset.card_map, Finset.card_range]
    _ ≤ _ := Finset.card_le_card hsub

/-- **Falsifier of the wheel route.** For every fixed wheel `n ≡ r (mod Q)`,
every level `s` and every `c > 0`, eventually at most a `c` fraction of the
wheel below `N` has short mass `≤ s`. -/
theorem wheel_drought_relative_zero (Q r : ℕ) (hQ : 0 < Q) (hr : r < Q) (s : ℝ)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (wheelDroughtCount Q r s N : ℝ) ≤ c * wheelCount Q r N := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hε : 0 < c / (2 * Q) := by positivity
  have h1 : ∀ᶠ N : ℕ in atTop, (wheelDroughtCount Q r s N : ℝ) / N < c / (2 * Q) :=
    (wheelDroughtCount_density_zero Q r s).eventually (gt_mem_nhds hε)
  filter_upwards [h1, eventually_ge_atTop (2 * Q)] with N hN hNQ
  have hNpos' : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNpos'
  have hw : ((N / Q : ℕ) : ℝ) ≤ wheelCount Q r N := by
    exact_mod_cast wheelCount_ge Q r N hQ hr
  have hq1 : 1 ≤ N / Q := (Nat.le_div_iff_mul_le hQ).mpr (by omega)
  have hlt : N < Q * (N / Q + 1) := Nat.lt_mul_div_succ N hQ
  have hq1r : (1 : ℝ) ≤ ((N / Q : ℕ) : ℝ) := by exact_mod_cast hq1
  have hltr : (N : ℝ) ≤ (Q : ℝ) * (((N / Q : ℕ) : ℝ) + 1) := by
    exact_mod_cast hlt.le
  have hdiv : (N : ℝ) / (2 * Q) ≤ ((N / Q : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hq1r hQr.le]
  have hlt2 : (wheelDroughtCount Q r s N : ℝ) < c / (2 * Q) * N :=
    (div_lt_iff₀ hNpos).mp hN
  calc (wheelDroughtCount Q r s N : ℝ) ≤ c / (2 * Q) * N := hlt2.le
    _ = c * ((N : ℝ) / (2 * Q)) := by ring
    _ ≤ c * wheelCount Q r N := mul_le_mul_of_nonneg_left (hdiv.trans hw) hc.le

/-! ## Wall pieces: what divisibility can and cannot do -/

/-- Divisibility by `B!` kills every offset in `[2, B]`. -/
theorem factorial_dvd_kills {B n a : ℕ} (h : B.factorial ∣ n) (h2 : 2 ≤ a)
    (hB : a ≤ B) : FCReference.Erdos460.Proper n a := by
  have ha0 : 0 < a := by omega
  refine ⟨a.minFac, Nat.minFac_prime (by omega), Nat.minFac_le ha0, ?_⟩
  have hpB : a.minFac ∣ B.factorial :=
    Nat.dvd_factorial (Nat.minFac_pos a) ((Nat.minFac_le ha0).trans hB)
  exact Nat.dvd_sub (hpB.trans h) (Nat.minFac_dvd a)

/-- The primorial endpoint kills every offset in `[2, y]`. -/
theorem primorial_kills {y a : ℕ} (h2 : 2 ≤ a) (hy : a ≤ y) :
    FCReference.Erdos460.Proper (primorial y) a := by
  have ha0 : 0 < a := by omega
  have hp : a.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨a.minFac, hp, Nat.minFac_le ha0, ?_⟩
  have hpy : a.minFac ∣ primorial y := by
    unfold primorial
    have hmem : a.minFac ∈ (Finset.range (y + 1)).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by have := (Nat.minFac_le ha0).trans hy; omega, hp⟩
    exact Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem
  exact Nat.dvd_sub hpy (Nat.minFac_dvd a)

/-- **Growing prefix drought (classical primorial kill).** For every `y` the
endpoint `primorial y ≤ 4^y` has no rough offset in `[2, y]`; so the prefix
drought reaches `y ≥ log₄ n`. -/
theorem growing_prefix_drought (y : ℕ) :
    primorial y ≤ 4 ^ y ∧
      ∀ a, 2 ≤ a → a ≤ y → FCReference.Erdos460.Proper (primorial y) a :=
  ⟨primorial_le_four_pow y, fun _ h2 hy => primorial_kills h2 hy⟩

/-- **Divisibility stops at `y`.** If every prime `≤ y` divides `n`, then an offset
`y < a < n` is rough iff it has no prime factor `≤ y` and no prime in `(y, a]`
divides `n - a`.  The second condition is set by the residues of `n` modulo primes
above `y`, which divisibility does not choose. -/
theorem divisible_rough_iff {n y a : ℕ} (hdiv : ∀ p, p.Prime → p ≤ y → p ∣ n)
    (hya : y < a) (han : a < n) :
    FCReference.Erdos460.Rough n a ↔
      (∀ p, p.Prime → p ≤ y → ¬ p ∣ a) ∧
        (∀ p, p.Prime → y < p → p ≤ a → ¬ p ∣ n - a) := by
  constructor
  · intro hr
    constructor
    · intro p hp hpy hpa
      exact hr ⟨p, hp, by omega, Nat.dvd_sub (hdiv p hp hpy) hpa⟩
    · intro p hp _ hpa hpd
      exact hr ⟨p, hp, hpa, hpd⟩
  · rintro ⟨hsmall, hlarge⟩ ⟨p, hp, hpa, hpd⟩
    by_cases hpy : p ≤ y
    · apply hsmall p hp hpy
      have h1 : p ∣ n - (n - a) := Nat.dvd_sub (hdiv p hp hpy) hpd
      rwa [Nat.sub_sub_self han.le] at h1
    · exact hlarge p hp (by omega) hpa hpd

/-- **Top short band is prime-only.** For `n ≤ a^2` and `2a < n`, the offset `a`
is rough iff `n - a` is prime.  So on `√n ≤ a < n^(13/25)` the mass jaw is
exactly a lower bound for primes in `(n - n^(13/25), n - √n]`. -/
theorem top_band_rough_iff_prime {n a : ℕ} (hsq : n ≤ a ^ 2) (h2a : 2 * a < n) :
    FCReference.Erdos460.Rough n a ↔ (n - a).Prime := by
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h
      simp at hsq
      omega
    · exact h
  have hlt : a < n - a := Nat.lt_sub_of_add_lt (by omega)
  have hm1 : 1 < n - a := lt_of_le_of_lt ha1 hlt
  constructor
  · intro ha
    by_contra hprime
    have hp : (n - a).minFac.Prime := Nat.minFac_prime (by omega)
    have hsq' : (n - a).minFac ^ 2 ≤ n - a :=
      Nat.minFac_sq_le_self (by omega) hprime
    have hpa : (n - a).minFac ≤ a := by
      by_contra h
      push Not at h
      have h3 : a ^ 2 < (n - a).minFac ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
      have h4 : n - a < n := Nat.sub_lt (by omega) ha1
      have : a ^ 2 < a ^ 2 :=
        lt_of_lt_of_le (lt_trans (lt_of_lt_of_le h3 hsq') h4) hsq
      exact lt_irrefl _ this
    exact ha ⟨(n - a).minFac, hp, hpa, Nat.minFac_dvd (n - a)⟩
  · rintro hprime ⟨p, hp, hpa, hpd⟩
    have := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hpd
    omega

/-- Band form: on a window `[lo, hi]` with `n ≤ lo^2` and `2 hi < n`, a rough offset
exists iff a prime `n - a` exists. -/
theorem top_band_exists_iff (n lo hi : ℕ) (hlo : n ≤ lo ^ 2) (hhi : 2 * hi < n) :
    (∃ a ∈ Finset.Icc lo hi, FCReference.Erdos460.Rough n a) ↔
      (∃ a ∈ Finset.Icc lo hi, (n - a).Prime) := by
  have key : ∀ a ∈ Finset.Icc lo hi,
      (FCReference.Erdos460.Rough n a ↔ (n - a).Prime) := by
    intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha
    exact top_band_rough_iff_prime (hlo.trans (Nat.pow_le_pow_left h1 2)) (by omega)
  constructor
  · rintro ⟨a, ha, hr⟩
    exact ⟨a, ha, (key a ha).mp hr⟩
  · rintro ⟨a, ha, hp⟩
    exact ⟨a, ha, (key a ha).mpr hp⟩

end OppositeJaw460
