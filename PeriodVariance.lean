import DensityOne

/-! # Erdős 460: the period variance of the truncated rough sum is bounded

This file proves the `hVar` hypothesis of `Erdos460.DensityOne.theoremB_of_mean_var`
(Theorem A of the written note, period form) **without hypotheses**:

`periodVar_roughTrunc_le : periodVar (roughTrunc D) (primorial D) ≤ 2` for every `D`.

The proof is finite CRT arithmetic over one primorial period, organised around one lemma
(`sum_prod_local_le`, the *prefix-sign lemma*): for a finite set `S` of primes the pair factors
`c(h) = ∏_{p ∈ S} (p - 2 + 1[p ∣ h])` satisfy `∑_{h=1}^{H} c(h) ≤ H · ∏_{p ∈ S} (p-1)²/p` for
every `H`.  Expanding the product over subsets `T ⊆ S` writes `c(h)` as a nonnegative
combination of the divisibility indicators `1[∏T ∣ h]`, mixing prime (`|T| = 1`) and composite
(`|T| ≥ 2`) moduli, and each indicator has prefix count `⌊H/∏T⌋ ≤ H/∏T`.

Steps:
* `card_filter_and_of_coprime` — CRT product count for predicates periodic modulo coprime moduli;
* `card_avoid_two_prime`, `card_avoid_two_prod` — residues avoiding two classes modulo each prime;
* `card_roughAt_mul`, `card_pair_mul` — one- and two-offset counts over a primorial period;
* `Cv_eq` — covariance of `I_a/a` and `I_b/b` is `(1/(aφ_a))·(V_b/b)·(c(b-a) - φ_a²/a#)`;
* `abel_nonpos` — Abel summation against the nonincreasing weight `V_b/b`;
* `row_nonpos` — each row of later covariances sums to a nonpositive number;
* `periodVar_roughTrunc_le` — diagonal `≤ ∑ 1/a² ≤ 2`, off-diagonal `≤ 0`.

Consequently `theoremB_of_mertens` is Theorem B conditional only on `MertensLower`.
Written proof: `research/PeriodVarianceRowSign.md`.  The density-one statement is already
known (Li, arXiv:2606.17955); this is not a proof of pointwise divergence and not a
solution of Erdős 460. -/

open Finset

namespace Erdos460.PeriodVariance

/-- **CRT product count.** -/
theorem card_filter_and_of_coprime {Q R : ℕ} (hQ : 0 < Q) (hR : 0 < R) (hcop : Q.Coprime R)
    (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B]
    (hA : Function.Periodic A Q) (hB : Function.Periodic B R) :
    #{r ∈ range (Q * R) | A r ∧ B r} = #{r ∈ range Q | A r} * #{r ∈ range R | B r} := by
  rw [← card_product]
  refine card_bij (fun r _ ↦ (r % Q, r % R)) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_range] at hr
    simp only [mem_product, mem_filter, mem_range]
    refine ⟨⟨Nat.mod_lt _ hQ, ?_⟩, ⟨Nat.mod_lt _ hR, ?_⟩⟩
    · rw [hA.map_mod_nat]; exact hr.2.1
    · rw [hB.map_mod_nat]; exact hr.2.2
  · intro r₁ h₁ r₂ h₂ he
    simp only [mem_filter, mem_range] at h₁ h₂
    simp only [Prod.mk.injEq] at he
    have hm : r₁ ≡ r₂ [MOD Q * R] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨he.1, he.2⟩
    unfold Nat.ModEq at hm
    rwa [Nat.mod_eq_of_lt h₁.1, Nat.mod_eq_of_lt h₂.1] at hm
  · rintro ⟨x, y⟩ hxy
    simp only [mem_product, mem_filter, mem_range] at hxy
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop x y
    refine ⟨k % (Q * R), ?_, ?_⟩
    · have e1 : k % (Q * R) % Q = x := by
        rw [Nat.mod_mul_right_mod]; unfold Nat.ModEq at hk1; rw [hk1, Nat.mod_eq_of_lt hxy.1.1]
      have e2 : k % (Q * R) % R = y := by
        rw [Nat.mod_mul_left_mod]; unfold Nat.ModEq at hk2; rw [hk2, Nat.mod_eq_of_lt hxy.2.1]
      simp only [mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ (Nat.mul_pos hQ hR), ?_, ?_⟩
      · rw [← hA.map_mod_nat, e1]; exact hxy.1.2
      · rw [← hB.map_mod_nat, e2]; exact hxy.2.2
    · simp only [Prod.mk.injEq]
      constructor
      · rw [Nat.mod_mul_right_mod]; unfold Nat.ModEq at hk1; rw [hk1, Nat.mod_eq_of_lt hxy.1.1]
      · rw [Nat.mod_mul_left_mod]; unfold Nat.ModEq at hk2; rw [hk2, Nat.mod_eq_of_lt hxy.2.1]

/-- Local count at one prime: residues avoiding two classes. -/
theorem card_avoid_two_prime {p : ℕ} (hp : p.Prime) (u v : ℤ) :
    #((range p).filter fun r : ℕ ↦ ¬ (p : ℤ) ∣ (r : ℤ) - u ∧ ¬ (p : ℤ) ∣ (r : ℤ) - v) =
      p - 2 + if (p : ℤ) ∣ v - u then 1 else 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have key : ∀ (r : ℕ) (w : ℤ), (p : ℤ) ∣ (r : ℤ) - w ↔ ((r : ZMod p)) = (w : ZMod p) := by
    intro r w
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero
  have hc : #((range p).filter fun r : ℕ ↦ ¬ (p : ℤ) ∣ (r : ℤ) - u ∧ ¬ (p : ℤ) ∣ (r : ℤ) - v) =
      #((univ : Finset (ZMod p)) \ {(u : ZMod p), (v : ZMod p)}) := by
    apply card_nbij' (fun r : ℕ ↦ (r : ZMod p)) (fun x : ZMod p ↦ x.val)
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, key] at hr
      simp only [coe_sdiff, coe_univ, coe_insert, coe_singleton, Set.mem_sdiff, Set.mem_univ,
        Set.mem_insert_iff, Set.mem_singleton_iff, true_and, not_or]
      exact hr.2
    · intro x hx
      simp only [coe_sdiff, coe_univ, coe_insert, coe_singleton, Set.mem_sdiff, Set.mem_univ,
        Set.mem_insert_iff, Set.mem_singleton_iff, true_and, not_or] at hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, key, ZMod.natCast_zmod_val]
      exact ⟨ZMod.val_lt x, hx⟩
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hr
      exact ZMod.val_cast_of_lt hr.1
    · intro x _
      simp
  rw [hc, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
  have hdv : (p : ℤ) ∣ v - u ↔ (u : ZMod p) = (v : ZMod p) := by
    rw [eq_comm, ← sub_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl
  have h2 := hp.two_le
  by_cases h : (u : ZMod p) = (v : ZMod p)
  · have hd : (p : ℤ) ∣ v - u := hdv.mpr h
    simp only [hd, ↓reduceIte, h, insert_eq_self.mpr (mem_singleton_self _), card_singleton]
    omega
  · have hd : ¬ (p : ℤ) ∣ v - u := fun hh ↦ h (hdv.mp hh)
    simp only [hd, ↓reduceIte, card_pair h]
    omega


theorem dvd_shift_iff {q m : ℕ} (hq : q ∣ m) (r : ℕ) (w : ℤ) :
    (q : ℤ) ∣ ((r + m : ℕ) : ℤ) - w ↔ (q : ℤ) ∣ (r : ℤ) - w := by
  have he : ((r + m : ℕ) : ℤ) - w = ((r : ℤ) - w) + (m : ℤ) := by push_cast; ring
  rw [he]
  exact dvd_add_left (Int.natCast_dvd_natCast.mpr hq)

/-- **Multiplicativity of the two-class avoidance count** over a finite set of primes. -/
theorem card_avoid_two_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (u v : ℤ) :
    #((range (∏ p ∈ S, p)).filter fun r : ℕ ↦
        ∀ p ∈ S, ¬ (p : ℤ) ∣ (r : ℤ) - u ∧ ¬ (p : ℤ) ∣ (r : ℤ) - v) =
      ∏ p ∈ S, (p - 2 + if (p : ℤ) ∣ v - u then 1 else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    rw [prod_insert hpS, prod_insert hpS, ← ih hS', ← card_avoid_two_prime hp u v]
    have hcop : p.Coprime (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hS' q hq)).mpr (fun h ↦ hpS (h ▸ hq))
    have hPpos : 0 < ∏ q ∈ S, q := prod_pos fun q hq ↦ (hS' q hq).pos
    rw [← card_filter_and_of_coprime hp.pos hPpos hcop]
    · congr 1
      apply filter_congr
      intro r _
      simp only [forall_mem_insert]
    · intro r
      simp only [dvd_shift_iff (dvd_refl p)]
    · intro r
      apply propext
      refine forall_congr' fun q ↦ imp_congr_right fun hq ↦ ?_
      rw [dvd_shift_iff (dvd_prod_of_mem (fun p : ℕ ↦ p) hq), dvd_shift_iff (dvd_prod_of_mem (fun p : ℕ ↦ p) hq)]

/-- Products of `0/1` divisibility indicators over distinct primes. -/
theorem prod_ind_dvd (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (h : ℕ) :
    (∏ p ∈ T, if p ∣ h then (1 : ℝ) else 0) = if (∏ p ∈ T, p) ∣ h then 1 else 0 := by
  classical
  rw [prod_boole]
  congr 1
  apply propext
  constructor
  · intro hall
    exact Finset.prod_primes_dvd h (fun p hp ↦ (hT p hp).prime) hall
  · intro hd p hp
    exact (dvd_prod_of_mem _ hp).trans hd

/-- **Prefix-sign lemma (one-sided CRT covariance).**  For a finite set `S` of primes, the
local pair factors `∏_{p ∈ S} (p - 2 + 1[p ∣ h])` have every prefix sum at most `H` times their
mean `∏_{p ∈ S} (p - 1)^2 / p`. -/
theorem sum_prod_local_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (H : ℕ) :
    ∑ h ∈ Ioc 0 H, ∏ p ∈ S, (((p : ℝ) - 2) + if p ∣ h then 1 else 0) ≤
      H * ∏ p ∈ S, (((p : ℝ) - 1) ^ 2 / p) := by
  classical
  have hexp : ∀ h, ∏ p ∈ S, (((p : ℝ) - 2) + if p ∣ h then 1 else 0) =
      ∑ T ∈ S.powerset, (∏ p ∈ T, if p ∣ h then (1 : ℝ) else 0) * ∏ p ∈ S \ T, ((p : ℝ) - 2) := by
    intro h
    rw [← prod_add]
    exact prod_congr rfl fun p _ ↦ add_comm _ _
  have hfin : ∏ p ∈ S, (((p : ℝ) - 1) ^ 2 / p) =
      ∑ T ∈ S.powerset, (∏ p ∈ T, (1 / (p : ℝ))) * ∏ p ∈ S \ T, ((p : ℝ) - 2) := by
    rw [← prod_add]
    refine prod_congr rfl fun p hp ↦ ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
    field_simp
    ring
  simp_rw [hexp]
  rw [sum_comm, hfin, mul_sum]
  apply sum_le_sum
  intro T hT
  have hTS : T ⊆ S := mem_powerset.mp hT
  have hTp : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (hTS hp)
  have hc : 0 ≤ ∏ p ∈ S \ T, ((p : ℝ) - 2) := prod_nonneg fun p hp ↦ by
    have := (hS p (sdiff_subset hp)).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  rw [← sum_mul]
  simp_rw [prod_ind_dvd T hTp]
  rw [sum_boole]
  have hq : 0 < ∏ p ∈ T, p := prod_pos fun p hp ↦ (hTp p hp).pos
  have hcount : (#{h ∈ Ioc 0 H | (∏ p ∈ T, p) ∣ h} : ℝ) ≤ (H : ℝ) * ∏ p ∈ T, (1 / (p : ℝ)) := by
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod, ← div_eq_mul_one_div]
    exact Nat.cast_div_le
  calc (#{h ∈ Ioc 0 H | (∏ p ∈ T, p) ∣ h} : ℝ) * ∏ p ∈ S \ T, ((p : ℝ) - 2)
      ≤ ((H : ℝ) * ∏ p ∈ T, (1 / (p : ℝ))) * ∏ p ∈ S \ T, ((p : ℝ) - 2) :=
        mul_le_mul_of_nonneg_right hcount hc
    _ = _ := by ring

/-- **Abel summation with a nonincreasing nonnegative weight.** -/
theorem abel_nonpos (w x : ℕ → ℝ) (H : ℕ) (hw : ∀ h, 0 ≤ w h) (hmono : ∀ h, w (h + 1) ≤ w h)
    (hx : ∀ K ≤ H, ∑ h ∈ Ioc 0 K, x h ≤ 0) : ∑ h ∈ Ioc 0 H, w h * x h ≤ 0 := by
  have key : ∀ K ≤ H, ∑ h ∈ Ioc 0 K, w h * x h ≤ w K * ∑ h ∈ Ioc 0 K, x h := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ K ih =>
      intro hK
      rw [sum_Ioc_succ_top (Nat.zero_le K), sum_Ioc_succ_top (Nat.zero_le K)]
      have h1 := ih (by omega)
      have hS : ∑ h ∈ Ioc 0 K, x h ≤ 0 := hx K (by omega)
      have h2 : w K * ∑ h ∈ Ioc 0 K, x h ≤ w (K + 1) * ∑ h ∈ Ioc 0 K, x h :=
        mul_le_mul_of_nonpos_right (hmono K) hS
      nlinarith
  exact (key H le_rfl).trans (mul_nonpos_of_nonneg_of_nonpos (hw H) (hx H le_rfl))


/-! ## The rough indicator over one primorial period -/

open Erdos460.DensityOne

/-- Finset form of the rough condition: no prime `p ≤ t` divides `r - w`. -/
def RoughAt (t : ℕ) (w : ℤ) (r : ℕ) : Prop := ∀ p ∈ Nat.primesLE t, ¬ (p : ℤ) ∣ (r : ℤ) - w

instance (t : ℕ) (w : ℤ) : DecidablePred (RoughAt t w) := fun r ↦ by
  unfold RoughAt; infer_instance

theorem roughOffset_iff_roughAt (a r : ℕ) : RoughOffset a r ↔ RoughAt a a r := by
  unfold RoughOffset RoughAt
  simp only [Nat.mem_primesLE]
  constructor
  · intro h p hp; exact h p hp.2 hp.1
  · intro h p hp hpa; exact h p ⟨hpa, hp⟩

/-- `φ_t = ∏_{p ≤ t} (p - 1) = φ(t#)`. -/
def phiP (t : ℕ) : ℕ := ∏ p ∈ Nat.primesLE t, (p - 1)

/-- The complementary modulus `D# / t# = ∏_{t < p ≤ D} p`. -/
def complP (t D : ℕ) : ℕ := ∏ p ∈ Nat.primesLE D \ Nat.primesLE t, p

theorem primorial_eq_prod (t : ℕ) : primorial t = ∏ p ∈ Nat.primesLE t, p := rfl

theorem primorial_eq_mul {t D : ℕ} (h : t ≤ D) : primorial D = primorial t * complP t D := by
  rw [primorial_eq_prod, primorial_eq_prod, complP, mul_comm,
    prod_sdiff (Nat.primesLE_mono h)]

theorem coprime_complP (t D : ℕ) : (primorial t).Coprime (complP t D) := by
  rw [primorial_eq_prod]
  apply Nat.Coprime.prod_left; intro p hp
  apply Nat.Coprime.prod_right; intro q hq
  have hp' := Nat.mem_primesLE.mp hp
  have hq' := mem_sdiff.mp hq
  have hq'' := Nat.mem_primesLE.mp hq'.1
  refine (Nat.coprime_primes hp'.2 hq''.2).mpr ?_
  rintro rfl; exact hq'.2 hp

theorem complP_pos (t D : ℕ) : 0 < complP t D :=
  prod_pos fun _p hp ↦ (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2.pos

theorem phiP_pos (t : ℕ) : 0 < phiP t :=
  prod_pos fun p hp ↦ by have := (Nat.mem_primesLE.mp hp).2.two_le; omega

theorem roughAt_periodic (t : ℕ) (w : ℤ) : Function.Periodic (RoughAt t w) (primorial t) := by
  intro r
  apply propext
  unfold RoughAt
  refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_
  rw [primorial_eq_prod, dvd_shift_iff (dvd_prod_of_mem (fun p : ℕ ↦ p) hp)]

/-- Count of one rough condition over a primorial period: `#{RoughAt t w} · t# = D# · φ_t`. -/
theorem card_roughAt_mul {t D : ℕ} (h : t ≤ D) (w : ℤ) :
    #{r ∈ range (primorial D) | RoughAt t w r} * primorial t = primorial D * phiP t := by
  have hc := card_filter_and_of_coprime (primorial_pos t) (complP_pos t D) (coprime_complP t D)
      (RoughAt t w) (fun _ ↦ True) (roughAt_periodic t w) (fun _ ↦ rfl)
  have hR : #{r ∈ range (complP t D) | True} = complP t D := by simp
  simp only [and_true] at hc
  rw [hR] at hc
  have hA : #{r ∈ range (primorial t) | RoughAt t w r} = phiP t := by
    have := card_avoid_two_prod (Nat.primesLE t) (fun p hp ↦ (Nat.mem_primesLE.mp hp).2) w w
    simp only [and_self, sub_self, dvd_zero, ↓reduceIte] at this
    rw [primorial_eq_prod]
    unfold RoughAt
    rw [this]
    unfold phiP
    exact prod_congr rfl fun p hp ↦ by have := (Nat.mem_primesLE.mp hp).2.two_le; omega
  rw [primorial_eq_mul h, hc, hA]
  ring

/-- The pair factor `∏_{p ≤ a} (p - 2 + 1[p ∣ b - a])`. -/
def pairP (a : ℕ) (u v : ℤ) : ℕ := ∏ p ∈ Nat.primesLE a, (p - 2 + if (p : ℤ) ∣ v - u then 1 else 0)

/-- **Two-offset CRT count.** For `a ≤ b ≤ D`,
`#{RoughAt a a ∧ RoughAt b b} · φ_a = #{RoughAt b b} · pairP a a b`. -/
theorem card_pair_mul {a b D : ℕ} (hab : a ≤ b) (hbD : b ≤ D) :
    #{r ∈ range (primorial D) | RoughAt a a r ∧ RoughAt b b r} * phiP a =
      #{r ∈ range (primorial D) | RoughAt b b r} * pairP a a b := by
  classical
  set Tail : ℕ → Prop := fun r ↦ ∀ p ∈ Nat.primesLE b \ Nat.primesLE a, ¬ (p : ℤ) ∣ (r : ℤ) - b
  set Pair : ℕ → Prop := fun r ↦ ∀ p ∈ Nat.primesLE a, ¬ (p : ℤ) ∣ (r : ℤ) - a ∧ ¬ (p : ℤ) ∣ (r : ℤ) - b
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := Nat.primesLE_mono hab
  have hsplit : ∀ r, RoughAt b b r ↔ RoughAt a b r ∧ Tail r := by
    intro r
    unfold RoughAt
    constructor
    · intro h; exact ⟨fun p hp ↦ h p (hsub hp), fun p hp ↦ h p (mem_sdiff.mp hp).1⟩
    · rintro ⟨h1, h2⟩ p hp
      by_cases hpa : p ∈ Nat.primesLE a
      · exact h1 p hpa
      · exact h2 p (mem_sdiff.mpr ⟨hp, hpa⟩)
  have hpair : ∀ r, RoughAt a a r ∧ RoughAt b b r ↔ Pair r ∧ Tail r := by
    intro r
    rw [hsplit]
    unfold RoughAt
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun p hp ↦ ⟨h1 p hp, h2 p hp⟩, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨fun p hp ↦ (h1 p hp).1, fun p hp ↦ (h1 p hp).2, h3⟩
  have hTail : Function.Periodic Tail (complP a D) := by
    intro r
    apply propext
    refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_
    have hpD : p ∈ Nat.primesLE D \ Nat.primesLE a :=
      mem_sdiff.mpr ⟨Nat.primesLE_mono hbD (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
    rw [show complP a D = ∏ p ∈ Nat.primesLE D \ Nat.primesLE a, p from rfl,
      dvd_shift_iff (dvd_prod_of_mem (fun p : ℕ ↦ p) hpD)]
  have hPair : Function.Periodic Pair (primorial a) := by
    intro r
    apply propext
    refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_
    rw [primorial_eq_prod, dvd_shift_iff (dvd_prod_of_mem (fun p : ℕ ↦ p) hp),
      dvd_shift_iff (dvd_prod_of_mem (fun p : ℕ ↦ p) hp)]
  have e1 : #{r ∈ range (primorial D) | RoughAt a a r ∧ RoughAt b b r} =
      #{r ∈ range (primorial a) | Pair r} * #{r ∈ range (complP a D) | Tail r} := by
    rw [primorial_eq_mul (hab.trans hbD), ← card_filter_and_of_coprime (primorial_pos a)
      (complP_pos a D) (coprime_complP a D) Pair Tail hPair hTail]
    congr 1
    exact filter_congr fun r _ ↦ hpair r
  have e2 : #{r ∈ range (primorial D) | RoughAt b b r} =
      #{r ∈ range (primorial a) | RoughAt a b r} * #{r ∈ range (complP a D) | Tail r} := by
    rw [primorial_eq_mul (hab.trans hbD), ← card_filter_and_of_coprime (primorial_pos a)
      (complP_pos a D) (coprime_complP a D) (RoughAt a b) Tail (roughAt_periodic a b) hTail]
    congr 1
    exact filter_congr fun r _ ↦ hsplit r
  have hc : #{r ∈ range (primorial a) | Pair r} = pairP a a b := by
    rw [primorial_eq_prod]
    exact card_avoid_two_prod (Nat.primesLE a) (fun p hp ↦ (Nat.mem_primesLE.mp hp).2) a b
  have hA : #{r ∈ range (primorial a) | RoughAt a b r} = phiP a := by
    have := card_avoid_two_prod (Nat.primesLE a) (fun p hp ↦ (Nat.mem_primesLE.mp hp).2) b b
    simp only [and_self, sub_self, dvd_zero, ↓reduceIte] at this
    rw [primorial_eq_prod]
    unfold RoughAt
    rw [this]
    unfold phiP
    exact prod_congr rfl fun p hp ↦ by have := (Nat.mem_primesLE.mp hp).2.two_le; omega
  rw [e1, e2, hc, hA]
  ring


/-! ## Variance expansion over one period -/

theorem periodVar_sum_eq {P : ℕ} (hP : 0 < P) (s : Finset ℕ) (X : ℕ → ℕ → ℝ) :
    periodVar (fun r ↦ ∑ a ∈ s, X a r) P =
      ∑ a ∈ s, ∑ b ∈ s, ((∑ r ∈ range P, X a r * X b r) / P -
        ((∑ r ∈ range P, X a r) / P) * ((∑ r ∈ range P, X b r) / P)) := by
  have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  set m : ℕ → ℝ := fun a ↦ (∑ r ∈ range P, X a r) / P with hm
  have hmean : periodMean (fun r ↦ ∑ a ∈ s, X a r) P = ∑ a ∈ s, m a := by
    unfold periodMean; rw [sum_comm, sum_div]
  have hsum : ∀ a, ∑ r ∈ range P, X a r = P * m a := by
    intro a; simp only [hm]; field_simp
  have hcov : ∀ a b, ∑ r ∈ range P, (X a r - m a) * (X b r - m b) =
      ∑ r ∈ range P, X a r * X b r - P * (m a * m b) := by
    intro a b
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul, hsum]
    ring
  unfold periodVar
  rw [hmean]
  have hpt : ∀ r, (∑ a ∈ s, X a r - ∑ a ∈ s, m a) ^ 2 =
      ∑ a ∈ s, ∑ b ∈ s, (X a r - m a) * (X b r - m b) := by
    intro r; rw [← sum_sub_distrib, sq, sum_mul_sum]
  simp_rw [hpt]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [hcov, sub_div, mul_div_cancel_left₀ _ hP']

theorem sum_sum_symm (s : Finset ℕ) (C : ℕ → ℕ → ℝ) (hC : ∀ a b, C a b = C b a) :
    ∑ a ∈ s, ∑ b ∈ s, C a b =
      ∑ a ∈ s, C a a + 2 * ∑ a ∈ s, ∑ b ∈ s with a < b, C a b := by
  have h1 : ∀ a ∈ s, ∑ b ∈ s, C a b =
      C a a + ∑ b ∈ s with a < b, C a b + ∑ b ∈ s with b < a, C a b := by
    intro a ha
    rw [← sum_filter_add_sum_filter_not s (fun b ↦ a < b)]
    rw [← sum_filter_add_sum_filter_not (s.filter fun b ↦ ¬ a < b) (fun b ↦ b < a)]
    have e1 : ((s.filter fun b ↦ ¬ a < b).filter fun b ↦ ¬ b < a) = {a} := by
      ext b
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; omega
      · rintro rfl; exact ⟨⟨ha, lt_irrefl _⟩, lt_irrefl _⟩
    have e2 : ((s.filter fun b ↦ ¬ a < b).filter fun b ↦ b < a) = s.filter (fun b ↦ b < a) := by
      rw [filter_filter]; exact filter_congr fun b _ ↦ by omega
    rw [e1, e2, sum_singleton]
    ring
  rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib]
  have h2 : ∑ a ∈ s, ∑ b ∈ s with b < a, C a b = ∑ a ∈ s, ∑ b ∈ s with a < b, C a b := by
    rw [sum_comm' (t' := s) (s' := fun b ↦ s.filter (b < ·))
      (fun a b ↦ by simp only [mem_filter]; tauto)]
    exact sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ hC a b
  rw [h2]
  ring

/-! ## Assembly: the period variance of `R_D` is at most `2` -/

/-- The rough indicator `I_a(r)`. -/
noncomputable def ind (a r : ℕ) : ℝ := if RoughAt a a r then 1 else 0

theorem roughTrunc_eq (D : ℕ) :
    roughTrunc D = fun r ↦ ∑ a ∈ Icc 1 D, ind a r / a := by
  funext r
  unfold roughTrunc ind
  refine sum_congr rfl fun a _ ↦ ?_
  have := roughOffset_iff_roughAt a r
  split_ifs with h1 h2 h2 <;> simp_all

theorem sum_ind (a P : ℕ) : ∑ r ∈ range P, ind a r = #{r ∈ range P | RoughAt a a r} := by
  unfold ind; rw [sum_boole]

theorem sum_ind_mul (a b P : ℕ) : ∑ r ∈ range P, ind a r * ind b r =
    #{r ∈ range P | RoughAt a a r ∧ RoughAt b b r} := by
  unfold ind
  simp_rw [ite_zero_mul_ite_zero, mul_one]
  rw [sum_boole]

/-- `V_t = φ_t / t# = ∏_{p ≤ t} (1 - 1/p)` in real form. -/
noncomputable def V (t : ℕ) : ℝ := (phiP t : ℝ) / primorial t

theorem V_eq_prod (t : ℕ) : V t = ∏ p ∈ Nat.primesLE t, (((p : ℝ) - 1) / p) := by
  unfold V phiP
  rw [primorial_eq_prod, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  have := (Nat.mem_primesLE.mp hp).2.one_le
  rw [Nat.cast_sub this, Nat.cast_one]

theorem V_nonneg (t : ℕ) : 0 ≤ V t := by unfold V; positivity

theorem V_succ_le (t : ℕ) : V (t + 1) ≤ V t := by
  rw [V_eq_prod, V_eq_prod, ← prod_sdiff (Nat.primesLE_mono (Nat.le_succ t))]
  have hg0 : ∀ p ∈ Nat.primesLE (t + 1), 0 ≤ ((p : ℝ) - 1) / p := fun p hp ↦ by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
    exact div_nonneg (by linarith) (by linarith)
  have hg1 : ∀ p ∈ Nat.primesLE (t + 1), ((p : ℝ) - 1) / p ≤ 1 := fun p hp ↦ by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
    rw [div_le_one (by linarith)]; linarith
  have hA : ∏ p ∈ Nat.primesLE (t + 1) \ Nat.primesLE t, ((p : ℝ) - 1) / p ≤ 1 :=
    prod_le_one₀ (fun p hp ↦ hg0 p (sdiff_subset hp)) (fun p hp ↦ hg1 p (sdiff_subset hp))
  have hB : 0 ≤ ∏ p ∈ Nat.primesLE t, ((p : ℝ) - 1) / p :=
    prod_nonneg fun p hp ↦ hg0 p (Nat.primesLE_mono (Nat.le_succ t) hp)
  calc (∏ p ∈ Nat.primesLE (t + 1) \ Nat.primesLE t, ((p : ℝ) - 1) / p) *
        ∏ p ∈ Nat.primesLE t, ((p : ℝ) - 1) / p
      ≤ 1 * ∏ p ∈ Nat.primesLE t, ((p : ℝ) - 1) / p := mul_le_mul_of_nonneg_right hA hB
    _ = _ := one_mul _

/-- The real pair factor `∏_{p ≤ a} (p - 2 + 1[p ∣ h])`. -/
noncomputable def pairR (a h : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE a, (((p : ℝ) - 2) + if p ∣ h then 1 else 0)

theorem pairP_cast (a h : ℕ) : (pairP a a (a + h) : ℝ) = pairR a h := by
  unfold pairP pairR
  rw [Nat.cast_prod]
  refine prod_congr rfl fun p hp ↦ ?_
  have h2 := (Nat.mem_primesLE.mp hp).2.two_le
  have hd : (p : ℤ) ∣ (a : ℤ) + (h : ℤ) - (a : ℤ) ↔ p ∣ h := by
    rw [add_sub_cancel_left]
    exact Int.natCast_dvd_natCast
  by_cases hph : p ∣ h
  · rw [if_pos (hd.mpr hph), if_pos hph]; push_cast [Nat.cast_sub h2]; ring
  · rw [if_neg (fun hh ↦ hph (hd.mp hh)), if_neg hph]; push_cast [Nat.cast_sub h2]; ring

theorem phiP_sq_div (a : ℕ) :
    ((phiP a : ℝ) ^ 2 / primorial a) = ∏ p ∈ Nat.primesLE a, (((p : ℝ) - 1) ^ 2 / p) := by
  unfold phiP
  rw [primorial_eq_prod, Nat.cast_prod, Nat.cast_prod, ← prod_pow, ← prod_div_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  have := (Nat.mem_primesLE.mp hp).2.one_le
  rw [Nat.cast_sub this, Nat.cast_one]

/-- The covariance of two rough indicators, normalized by `ab`. -/
noncomputable def Cv (D a b : ℕ) : ℝ :=
  (∑ r ∈ range (primorial D), (ind a r / a) * (ind b r / b)) / primorial D -
    ((∑ r ∈ range (primorial D), ind a r / a) / primorial D) *
      ((∑ r ∈ range (primorial D), ind b r / b) / primorial D)

/-- **Covariance formula.** For `1 ≤ a < b ≤ D`,
`Cov(I_a/a, I_b/b) = (1/(a φ_a)) · (V_b / b) · (pair(a, b - a) - φ_a² / a#)`. -/
theorem Cv_eq {D a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbD : b ≤ D) :
    Cv D a b = (1 / (a * phiP a)) * (V b / b) *
      (pairR a (b - a) - (phiP a : ℝ) ^ 2 / primorial a) := by
  have hP : (primorial D : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos D).ne'
  have hPa : (primorial a : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos a).ne'
  have hPb : (primorial b : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos b).ne'
  have hφ : (phiP a : ℝ) ≠ 0 := by exact_mod_cast (phiP_pos a).ne'
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have G1a := card_roughAt_mul (show a ≤ D by omega) (a : ℤ)
  have G1b := card_roughAt_mul hbD (b : ℤ)
  have G2 := card_pair_mul hab.le hbD
  have hpair := pairP_cast a (b - a)
  rw [show ((a : ℤ) + ((b - a : ℕ) : ℤ)) = (b : ℤ) by omega] at hpair
  set Na := #{r ∈ range (primorial D) | RoughAt a a r}
  set Nb := #{r ∈ range (primorial D) | RoughAt b b r}
  set Nab := #{r ∈ range (primorial D) | RoughAt a a r ∧ RoughAt b b r}
  have hA : ∑ r ∈ range (primorial D), ind a r / a = Na / a := by rw [← sum_div, sum_ind]
  have hB : ∑ r ∈ range (primorial D), ind b r / b = Nb / b := by rw [← sum_div, sum_ind]
  have hAB : ∑ r ∈ range (primorial D), (ind a r / a) * (ind b r / b) = Nab / (a * b) := by
    simp_rw [div_mul_div_comm]; rw [← sum_div, sum_ind_mul]
  have G1a' : (Na : ℝ) * primorial a = primorial D * phiP a := by exact_mod_cast G1a
  have G1b' : (Nb : ℝ) * primorial b = primorial D * phiP b := by exact_mod_cast G1b
  have G2' : (Nab : ℝ) * phiP a = Nb * pairR a (b - a) := by
    rw [← hpair]; exact_mod_cast G2
  have hNa : (Na : ℝ) = primorial D * phiP a / primorial a := by
    rw [← G1a']; field_simp
  have hNab : (Nab : ℝ) = Nb * pairR a (b - a) / phiP a := by
    rw [← G2']; field_simp
  have hVb : V b = Nb / primorial D := by
    unfold V; rw [div_eq_div_iff hPb hP]
    linarith [G1b', mul_comm (phiP b : ℝ) (primorial D : ℝ)]
  unfold Cv
  rw [hA, hB, hAB, hNa, hNab, hVb]
  field_simp

theorem Cv_symm (D a b : ℕ) : Cv D a b = Cv D b a := by
  unfold Cv; rw [mul_comm ((∑ r ∈ range (primorial D), ind a r / a) / primorial D)]
  congr 2; exact sum_congr rfl fun r _ ↦ mul_comm _ _

theorem Cv_diag_le (D a : ℕ) : Cv D a a ≤ ((a : ℝ) ^ 2)⁻¹ := by
  have hP : (0 : ℝ) < primorial D := by exact_mod_cast primorial_pos D
  unfold Cv
  have h1 : ∀ r, (ind a r / a) * (ind a r / a) ≤ ((a : ℝ) ^ 2)⁻¹ := by
    intro r; unfold ind
    split_ifs
    · rw [div_mul_div_comm, one_mul, ← sq, one_div]
    · simp
  have h2 : (∑ r ∈ range (primorial D), (ind a r / a) * (ind a r / a)) / primorial D ≤
      ((a : ℝ) ^ 2)⁻¹ := by
    rw [div_le_iff₀ hP]
    calc _ ≤ ∑ r ∈ range (primorial D), ((a : ℝ) ^ 2)⁻¹ := sum_le_sum fun r _ ↦ h1 r
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  nlinarith [sq_nonneg ((∑ r ∈ range (primorial D), ind a r / a) / primorial D)]

/-- **Row sign.** For `1 ≤ a ≤ D`, the covariances of `I_a/a` with all later `I_b/b` sum to
a nonpositive number. -/
theorem row_nonpos {D a : ℕ} (ha : 1 ≤ a) (haD : a ≤ D) :
    ∑ b ∈ Icc 1 D with a < b, Cv D a b ≤ 0 := by
  have hset : (Icc 1 D).filter (a < ·) = (Ioc 0 (D - a)).map ⟨(a + ·), add_right_injective a⟩ := by
    ext b
    simp only [mem_filter, mem_Icc, mem_map, mem_Ioc, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨b - a, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨h, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hset, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ h ∈ Ioc 0 (D - a), Cv D a (a + h) =
      (1 / (a * phiP a)) * ((V (a + h) / ((a + h : ℕ) : ℝ)) *
        (pairR a h - (phiP a : ℝ) ^ 2 / primorial a)) := by
    intro h hh
    have hh' := mem_Ioc.mp hh
    rw [Cv_eq ha (by omega) (by omega), show a + h - a = h by omega]
    ring
  rw [sum_congr rfl hterm, ← mul_sum]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply abel_nonpos (fun h ↦ V (a + h) / ((a + h : ℕ) : ℝ))
    (fun h ↦ pairR a h - (phiP a : ℝ) ^ 2 / primorial a)
  · intro h; exact div_nonneg (V_nonneg _) (Nat.cast_nonneg _)
  · intro h
    have hpos : (0 : ℝ) < ((a + h : ℕ) : ℝ) := by exact_mod_cast (show 0 < a + h by omega)
    calc V (a + (h + 1)) / ((a + (h + 1) : ℕ) : ℝ) ≤ V (a + h) / ((a + (h + 1) : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (V_succ_le (a + h)) (Nat.cast_nonneg _)
      _ ≤ V (a + h) / ((a + h : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (V_nonneg _) hpos (by exact_mod_cast (by omega))
  · intro K _
    rw [sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, phiP_sq_div]
    have := sum_prod_local_le (Nat.primesLE a) (fun p hp ↦ (Nat.mem_primesLE.mp hp).2) K
    unfold pairR
    linarith

/-- **Theorem A (period form, unconditional).** The variance of the truncated rough sum `R_D`
over one primorial period is at most `2`, for every `D`. -/
theorem periodVar_roughTrunc_le (D : ℕ) : periodVar (roughTrunc D) (primorial D) ≤ 2 := by
  rw [roughTrunc_eq, periodVar_sum_eq (primorial_pos D)]
  rw [sum_sum_symm _ _ (fun a b ↦ by
    have := Cv_symm D a b; unfold Cv at this; exact this)]
  have hdiag : ∑ a ∈ Icc 1 D, Cv D a a ≤ 2 := by
    calc ∑ a ∈ Icc 1 D, Cv D a a ≤ ∑ a ∈ Icc 1 D, ((a : ℝ) ^ 2)⁻¹ :=
          sum_le_sum fun a _ ↦ Cv_diag_le D a
      _ ≤ 2 := by
        have := sum_Ioo_inv_sq_le (α := ℝ) 0 (D + 1)
        have e : Ioo 0 (D + 1) = Icc 1 D := by ext; simp; omega
        rw [e] at this; simpa using this
  have hrow : ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 D with a < b, Cv D a b ≤ 0 :=
    sum_nonpos fun a ha ↦ row_nonpos (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
  unfold Cv at hdiag hrow
  linarith

/-- The `hVar` hypothesis of `theoremB_of_mean_var` holds (with `K = 2`). -/
theorem hVar_roughTrunc : ∃ K, ∀ D, periodVar (roughTrunc D) (primorial D) ≤ K :=
  ⟨2, periodVar_roughTrunc_le⟩

/-- **Theorem B, conditional only on a Mertens-type lower bound.** -/
theorem theoremB_of_mertens (b : Bool) (A : ℕ → Finset ℕ) (hA : ∀ n, Greedy b n (A n))
    (hMertens : MertensLower) (T : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ (lowCount (fun n ↦ weight n (A n)) T N : ℝ) / N)
      Filter.atTop (nhds 0) :=
  theoremB_of_mertens_var b A hA hMertens hVar_roughTrunc T

end Erdos460.PeriodVariance
