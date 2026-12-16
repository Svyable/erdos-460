import Mathlib

/-!
# A deterministic weighted transfer for the rough tail of Erdős #460

Prefix count errors translate into weighted errors with no distribution assumption.
Above the square-root boundary, the only composite-free tail contribution not
registered by the prime count is the unit mark.
-/

namespace RoughTailAbel460

open Finset

def prefSum (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, f i

def weighted (f w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, w i * f i

theorem abel (f w : ℕ → ℝ) (n : ℕ) :
    weighted f w (n + 1) = w n * prefSum f (n + 1) +
      ∑ i ∈ range n, (w i - w (i + 1)) * prefSum f (i + 1) := by
  induction n with
  | zero => simp [weighted, prefSum]
  | succ n ih =>
      rw [show n + 1 + 1 = (n + 1) + 1 by rfl]
      rw [show weighted f w (n + 1 + 1) =
        weighted f w (n + 1) + w (n + 1) * f (n + 1) by
          simp only [weighted, sum_range_succ]]
      rw [ih, sum_range_succ]
      rw [show prefSum f (n + 1 + 1) = prefSum f (n + 1) + f (n + 1) by
        simp only [prefSum, sum_range_succ]]
      ring

theorem weighted_le (f g w : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hm : Antitone w)
    (hp : ∀ k, k ≤ n → prefSum f k ≤ prefSum g k) :
    weighted f w n ≤ weighted g w n := by
  cases n with
  | zero => simp [weighted]
  | succ n =>
      rw [abel, abel]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (hp _ le_rfl) (hw _)
      · apply sum_le_sum
        intro i hi
        have hil := mem_range.mp hi
        exact mul_le_mul_of_nonneg_left (hp _ (by omega))
          (sub_nonneg.mpr (hm (Nat.le_succ i)))

def ramp (c e : ℝ) (i : ℕ) : ℝ := e + if i = 0 then c else 0

theorem prefix_ramp (c e : ℝ) (n : ℕ) :
    prefSum (ramp c e) (n + 1) = c + e * (n + 1 : ℕ) := by
  simp only [prefSum, ramp, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [Finset.sum_ite_eq' _ _]
  simp
  ring

theorem weighted_ramp (c e : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    weighted (ramp c e) (w) (n+1) = c * w 0 + e * prefSum w (n+1) := by
  simp only [weighted, ramp, mul_add, sum_add_distrib]
  have h₁ : (∑ i ∈ range (n+1), w i * e) = e * prefSum w (n+1) := by
    simp only [prefSum, mul_sum, mul_comm]
  have h₂ : (∑ i ∈ range (n+1), w i * (if i = 0 then c else 0)) = c * w 0 := by
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' _ _]
    simp [mul_comm]
  rw [h₁, h₂, add_comm]

/-- Prefix discrepancies of affine size cost an entry charge plus a weighted rate charge. -/
theorem weighted_error (f w : ℕ → ℝ) (c e : ℝ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hm : Antitone w)
    (hp : ∀ k, 0 < k → k ≤ n + 1 → |prefSum f k| ≤ c + e * k) :
    |weighted f w (n+1)| ≤ c * w 0 + e * prefSum w (n+1) := by
  have pref (k : ℕ) (h₀ : 0 < k) : prefSum (ramp c e) k = c + e * k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h₀)
    exact prefix_ramp c e j
  have hneg (k : ℕ) : prefSum (fun i => - f i) k = -prefSum f k := by simp [prefSum]
  have wneg : weighted (fun i => - f i) w (n+1) = - weighted f w (n+1) := by
    simp [weighted, Finset.sum_neg_distrib]
  rw [abs_le]
  constructor
  · have h := weighted_le (fun i => - f i) (ramp c e) w (n+1) hw hm (by
      intro k hk
      by_cases h₀ : k = 0
      · simp [h₀, prefSum]
      rw [hneg, pref k (by omega)]
      exact neg_le_abs _ |>.trans (hp k (by omega) hk))
    rw [wneg, weighted_ramp] at h
    linarith
  · rw [← weighted_ramp c e w n]
    apply weighted_le _ _ _ _ hw hm
    intro k hk
    by_cases h₀ : k = 0
    · simp [h₀, prefSum]
    rw [pref k (by omega)]
    exact le_abs_self _ |>.trans (hp k (by omega) hk)


noncomputable def invWeight (start i : ℕ) : ℝ := 1 / ((start : ℝ) + i + 1)

theorem invWeight_pos (start i : ℕ) : 0 < invWeight start i := by
  unfold invWeight
  positivity

theorem invWeight_anti (start : ℕ) : Antitone (invWeight start) := by
  intro i j hij
  unfold invWeight
  apply one_div_le_one_div_of_le (by positivity)
  have hr : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  linarith

theorem shift_prefSum (f : ℕ → ℝ) (a k : ℕ) :
    prefSum (fun i => f (a+i)) k = prefSum f (a+k) - prefSum f a := by
  unfold prefSum
  rw [sum_range_add]
  ring

def isRough (d m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → d < p

theorem isRough_iff_prime_or_one {d m : ℕ} (hm : 0 < m) (hs : m ≤ d^2) :
    isRough d m ↔ (m.Prime ∧ d < m) ∨ m = 1 := by
  constructor
  · intro h
    by_cases h₁ : m = 1
    · exact Or.inr h₁
    by_cases hp : m.Prime
    · exact Or.inl ⟨hp, h m hp dvd_rfl⟩
    · have hlt := h m.minFac (Nat.minFac_prime h₁) m.minFac_dvd
      have hle := Nat.minFac_sq_le_self hm hp
      have hlt2 : d^2 < m.minFac^2 := Nat.pow_lt_pow_left hlt (by decide)
      omega
  · rintro (⟨hp, hl⟩ | rfl) p hpp hd
    · rcases hp.eq_one_or_self_of_dvd p hd with hp1 | rfl
      · exact (hpp.ne_one hp1).elim
      · exact hl
    · exact (hpp.ne_one (Nat.dvd_one.mp hd)).elim

noncomputable def primeOffset (N i : ℕ) : ℝ := by
  classical
  exact if (N - (i+1)).Prime then 1 else 0

noncomputable def roughOffset (N i : ℕ) : ℝ := by
  classical
  exact if isRough (i+1) (N-(i+1)) then 1 else 0

/-- Strict interior of the prime-only tail: no unit or reflected small-prime endpoints. -/
theorem tail_point (N i : ℕ) (hshort : 2 * (i + 1) < N)
    (hsq : N ≤ (i+1)^2) (hunit : i + 2 < N) :
    roughOffset N i = primeOffset N i := by
  classical
  have e := isRough_iff_prime_or_one (d := i+1) (m := N-(i+1))
    (by omega) (by omega)
  have h : isRough (i+1) (N-(i+1)) ↔ (N-(i+1)).Prime := by
    rw [e]
    simp [show i+1 < N-(i+1) by omega, show N-(i+1) ≠ 1 by omega]
  simp only [roughOffset, primeOffset, h]

theorem prefSum_sub_const (f : ℕ → ℝ) (ν : ℝ) (k : ℕ) :
    prefSum (fun i => f i - ν) k = prefSum f k - ν * k := by
  simp [prefSum, sum_sub_distrib, nsmul_eq_mul, mul_comm]

theorem weighted_sub_const (f w : ℕ → ℝ) (ν : ℝ) (k : ℕ) :
    weighted (fun i => f i - ν) w k = weighted f w k - ν * prefSum w k := by
  simp [weighted, prefSum, mul_sub, sum_sub_distrib, mul_sum, mul_comm]

/-- A conditional same-endpoint transfer from additive prime counts to exact rough tail mass.
The tested offsets are from start+1 through start+len+1, strictly before the midpoint.
The count hypothesis is needed only at start and the tested prefix endpoints. -/
theorem rough_tail_transfer (N start len : ℕ) (ν ε : ℝ)
    (hsq : N ≤ (start+1)^2)
    (hhalf : 2 * (start+len+1) < N)
    (hunit : start+len+2 < N)
    (hc : ∀ j, start ≤ j → j ≤ start+len+1 →
      |prefSum (primeOffset N) j - ν * j| ≤ ε * j) :
    |weighted (fun i => roughOffset N (start+i)) (invWeight start) (len+1)
        - ν * prefSum (invWeight start) (len+1)| ≤
      2 * (start : ℝ) * ε * invWeight start 0 +
        ε * prefSum (invWeight start) (len+1) := by
  let f : ℕ → ℝ := fun i => primeOffset N i - ν
  have hbound (j : ℕ) (hlo : start ≤ j) (hhi : j ≤ start+len+1) :
      |prefSum f j| ≤ ε * j := by
    rw [show prefSum f j = prefSum (primeOffset N) j - ν*j from
      prefSum_sub_const _ _ _]
    exact hc _ hlo hhi
  have h := weighted_error (fun i => f (start+i)) (invWeight start)
    (2*(start : ℝ)*ε) ε len (fun i => (invWeight_pos _ _).le) (invWeight_anti _) (by
      intro k _ hk
      rw [shift_prefSum]
      calc
        |prefSum f (start+k) - prefSum f start| ≤
            |prefSum f (start+k)| + |prefSum f start| := abs_sub _ _
        _ ≤ ε * (start+k : ℕ) + ε * start :=
          add_le_add (hbound _ (by omega) (by omega)) (hbound _ le_rfl (by omega))
        _ = 2 * (start : ℝ) * ε + ε * k := by push_cast; ring)
  rw [show weighted (fun i => f (start+i)) (invWeight start) (len+1) =
    weighted (fun i => primeOffset N (start+i)) (invWeight start) (len+1) -
      ν * prefSum (invWeight start) (len+1) from weighted_sub_const _ _ _ _] at h
  suffices eq : weighted (fun i => roughOffset N (start+i)) (invWeight start) (len+1) =
      weighted (fun i => primeOffset N (start+i)) (invWeight start) (len+1) by
    rwa [eq]
  unfold weighted
  apply sum_congr rfl
  intro i hi
  congr 1
  have hr := mem_range.mp hi
  apply tail_point N (start+i) (by omega) _ (by omega)
  exact hsq.trans (Nat.pow_le_pow_left (by omega) _)


/-! Source-faithful local copy of the FC 460 selection definitions. The selection
adapter below is from Svyable/erdos-460 e2c14e147e58, RoughClock. -/
namespace FC460Mirror
def greedyPrefix (includeZero : Bool) (n : ℕ) : ℕ → Finset ℕ
  | 0 => if includeZero then {0} else ∅
  | t + 1 =>
      let s := greedyPrefix includeZero n t
      if t + 1 = 1 ∨ ∀ b ∈ s, Nat.Coprime (n - (t + 1)) (n - b)
      then insert (t + 1) s else s

/-- Exactly the positive selected values strictly below n. -/
def selected (includeZero : Bool) (n : ℕ) : Finset ℕ :=
  (greedyPrefix includeZero n (n - 1)).filter (fun a => 0 < a ∧ a < n)

/-- The original subsum condition, including primes equal to a. -/
def Proper (n a : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ p ≤ a ∧ p ∣ n - a

/-- No prime at most a divides n-a; this handles n-a=1 correctly. -/
def Rough (n a : ℕ) : Prop := ¬ Proper n a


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

  exact Finset.mem_filter.mpr ⟨main (n-1) (by omega), ha, hn⟩

noncomputable def actualOffset (z : Bool) (N i : ℕ) : ℝ := by
  classical
  exact if i+1 ∈ selected z N ∧ Rough N (i+1) then 1 else 0

theorem rough_iff (N a : ℕ) : Rough N a ↔ isRough a (N-a) := by
  constructor
  · intro h p hp hd
    by_contra hh
    exact h ⟨p, hp, by omega, hd⟩
  · intro h hex
    obtain ⟨p, hp, hle, hd⟩ := hex
    exact (Nat.not_lt_of_ge hle) (h p hp hd)

theorem actual_eq (z : Bool) (N i : ℕ) (hi : i+1 < N) :
    actualOffset z N i = roughOffset N i := by
  classical
  have h : (i+1 ∈ selected z N ∧ Rough N (i+1)) ↔ isRough (i+1) (N-(i+1)) := by
    constructor
    · intro h
      exact (rough_iff _ _).mp h.2
    · intro h
      have hr := (rough_iff _ _).mpr h
      exact ⟨rough_selected (by omega) hi hr, hr⟩
  simp only [actualOffset, roughOffset, h]

/-- The same tail estimate on the actual selected offsets, for either convention. -/
theorem actual_tail_transfer (z : Bool) (N start len : ℕ) (ν ε : ℝ)
    (hsq : N ≤ (start+1)^2)
    (hhalf : 2 * (start+len+1) < N)
    (hc : ∀ j, start ≤ j → j ≤ start+len+1 →
      |prefSum (primeOffset N) j - ν * j| ≤ ε * j) :
    |weighted (fun i => actualOffset z N (start+i)) (invWeight start) (len+1)
        - ν * prefSum (invWeight start) (len+1)| ≤
      2 * (start : ℝ) * ε * invWeight start 0 +
        ε * prefSum (invWeight start) (len+1) := by
  suffices eq : weighted (fun i => actualOffset z N (start+i)) (invWeight start) (len+1)
      = weighted (fun i => roughOffset N (start+i)) (invWeight start) (len+1) by
    rw [eq]
    exact rough_tail_transfer N start len ν ε hsq hhalf (by omega) hc
  unfold weighted
  apply sum_congr rfl
  intro i hi
  have hr := mem_range.mp hi
  change invWeight start i * actualOffset z N (start+i) =
    invWeight start i * roughOffset N (start+i)
  rw [actual_eq z N (start+i) (by omega)]

/-- On the far side of the midpoint the unit is the only possible rough mark. -/
theorem far_tail_unit (z : Bool) (N i : ℕ) (hi : i+1 < N) (hfar : N ≤ 2 * (i+1)) :
    actualOffset z N i = if N = i+2 then 1 else 0 := by
  classical
  rw [actual_eq z N i hi]
  have he : isRough (i+1) (N-(i+1)) ↔ N = i+2 := by
    constructor
    · intro h
      by_contra hn
      have h₁ : N - (i+1) ≠ 1 := by omega
      have h₂ := h (N-(i+1)).minFac (Nat.minFac_prime h₁) (Nat.minFac_dvd _)
      have h₃ := Nat.le_of_dvd (by omega : 0 < N-(i+1)) (Nat.minFac_dvd (N-(i+1)))
      omega
    · intro hn p hp hd
      have h₁ : N-(i+1) = 1 := by omega
      rw [h₁] at hd
      exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
  simp only [roughOffset, he]

end FC460Mirror

end RoughTailAbel460

#print axioms RoughTailAbel460.abel
#print axioms RoughTailAbel460.weighted_le
#print axioms RoughTailAbel460.weighted_error
#print axioms RoughTailAbel460.isRough_iff_prime_or_one
#print axioms RoughTailAbel460.rough_tail_transfer
#print axioms RoughTailAbel460.FC460Mirror.actual_tail_transfer
#print axioms RoughTailAbel460.FC460Mirror.far_tail_unit

