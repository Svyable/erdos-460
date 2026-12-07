module
public import SieveMoments

@[expose] public section
open scoped BigOperators

namespace Erdos460.WeightedDivisorBudget

open Erdos460.SieveMoments

/-- All strictly ordered pairs of positions in a prefix of length h. -/
noncomputable def allPairs (w : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ i ∈ Finset.range h, ∑ t ∈ Finset.range (h-1-i), w i * w (i+t+1)

/-- The same rows, sampled at positive multiples of s. The index
j enumerates differences (j+1)*s, not the zero difference. -/
noncomputable def multiplePairs (w : ℕ → ℝ) (h s : ℕ) : ℝ :=
  ∑ i ∈ Finset.range h,
    ∑ j ∈ Finset.range ((h-1-i)/s), w i * w (i+(j+1)*s)

theorem allPairs_nonneg (w : ℕ → ℝ) (h : ℕ)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ allPairs w h := by
  unfold allPairs
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro t _
  exact mul_nonneg (hw i) (hw _)

/-- Global weighted ordered-pair bound, summed from the existing
row inequality. No assumption that the weights are constant. -/
theorem multiplePairs_mul_le (w : ℕ → ℝ) (h s : ℕ)
    (hw : Antitone w) (hn : ∀ i, 0 ≤ w i) (hs : 0 < s) :
    (s : ℝ) * multiplePairs w h s ≤ allPairs w h := by
  unfold multiplePairs allPairs
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact decreasing_pair_row_bound w hw hn i s (h-1-i) hs

/-- The full weighted divisor budget for any finite set of positive
divisors and any nonnegative coefficients. For the sieve, take the
squarefree coefficients c(s)=prod_{p|s} 1/(p-1). The separate arithmetic
Euler-product bound supplies the final bound on sum c(s)/s. -/
theorem divisor_budget (w : ℕ → ℝ) (h : ℕ) (S : Finset ℕ)
    (c : ℕ → ℝ) (hw : Antitone w) (hn : ∀ i, 0 ≤ w i)
    (hs : ∀ s ∈ S, 0 < s) (hc : ∀ s ∈ S, 0 ≤ c s) :
    (∑ s ∈ S, c s * multiplePairs w h s) ≤
      (∑ s ∈ S, c s / (s : ℝ)) * allPairs w h := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s hsm
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs s hsm
  have hm := multiplePairs_mul_le w h s hw hn (hs s hsm)
  have hd : multiplePairs w h s ≤ allPairs w h / (s : ℝ) :=
    (le_div_iff₀ hsR).2 (by simpa only [mul_comm] using hm)
  calc
    _ ≤ c s * (allPairs w h / (s : ℝ)) :=
      mul_le_mul_of_nonneg_left hd (hc s hsm)
    _ = c s / (s : ℝ) * allPairs w h := by ring

/-- Separate the combinatorial proof from the Euler-product estimate:
any nonnegative upper budget on the divisor coefficients transfers to
the weighted pair sum. -/
theorem divisor_budget_of_sum_le (w : ℕ → ℝ) (h : ℕ) (S : Finset ℕ)
    (c : ℕ → ℝ) (C : ℝ) (hw : Antitone w) (hn : ∀ i, 0 ≤ w i)
    (hs : ∀ s ∈ S, 0 < s) (hc : ∀ s ∈ S, 0 ≤ c s)
    (hC : (∑ s ∈ S, c s / (s : ℝ)) ≤ C) :
    (∑ s ∈ S, c s * multiplePairs w h s) ≤ C * allPairs w h :=
  (divisor_budget w h S c hw hn hs hc).trans
    (mul_le_mul_of_nonneg_right hC (allPairs_nonneg w h hn))

/-- The actual local Euler-product error has a telescoping upper
budget. The interval is [Y+1,Y+k+1), so Y=1 and k=0 are permitted. -/
theorem reciprocal_tail_interval (Y k : ℕ) (hY : 0 < Y) :
    (∑ q ∈ Finset.Ico (Y+1) (Y+k+1),
      1/((q:ℝ)*((q:ℝ)-1))) =
      1/(Y:ℝ) - 1/((Y:ℝ)+(k:ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htop : Y+1 ≤ Y+k+1 := by omega
    have hq : 1 < ((Y+k+1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 < Y+k+1 by omega)
    calc
      _ = (∑ q ∈ Finset.Ico (Y+1) (Y+k+1),
          1/((q:ℝ)*((q:ℝ)-1))) +
          1/((↑(Y+k+1):ℝ)*((↑(Y+k+1):ℝ)-1)) := by
        rw [show Y+(k+1)+1 = (Y+k+1)+1 by omega,
          Finset.sum_Ico_succ_top htop]
      _ = _ := by
        rw [ih, Erdos460.SieveCounts.telescoping_reciprocal _ hq]
        push_cast
        rw [show (Y:ℝ)+(k:ℝ)+1-1 = (Y:ℝ)+(k:ℝ) by ring]
        ring

/-- The finite Euler product is at most exp(1/Y) for any collection of
integer moduli above Y. Primality is not needed for this budget. -/
theorem local_error_product_bound (Q : Finset ℕ) (Y k : ℕ) (hY : 0 < Y)
    (hQ : ∀ q ∈ Q, Y < q ∧ q ≤ Y+k) :
    (∏ q ∈ Q, (1+1/((q:ℝ)*((q:ℝ)-1)))) ≤ Real.exp (1/(Y:ℝ)) := by
  let f : ℕ → ℝ := fun q => 1/((q:ℝ)*((q:ℝ)-1))
  have hnon (q : ℕ) (hq : Y < q) : 0 ≤ f q := by
    have hqr : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    unfold f
    positivity
  have hsub : Q ⊆ Finset.Ico (Y+1) (Y+k+1) := by
    intro q hq
    have hh := hQ q hq
    exact Finset.mem_Ico.mpr (by omega)
  have hsum : (∑ q ∈ Q, f q) ≤ 1/(Y:ℝ) := by
    calc
      _ ≤ ∑ q ∈ Finset.Ico (Y+1) (Y+k+1), f q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro q hq _
        exact hnon q (by have hh := Finset.mem_Ico.mp hq; omega)
      _ = 1/(Y:ℝ) - 1/((Y:ℝ)+(k:ℝ)) :=
        reciprocal_tail_interval Y k hY
      _ ≤ _ := sub_le_self _ (by positivity)
  exact (product_one_add_le_exp_sum Q f (fun q hq => hnon q (hQ q hq).1)).trans
    (Real.exp_le_exp.mpr hsum)

/-- The exact squarefree-subset expansion of the local budget.
The divisor identification is a separate finite factorization lemma;
this form avoids assuming that arbitrary moduli are distinct primes. -/
theorem local_error_powerset_bound (Q : Finset ℕ) (Y k : ℕ) (hY : 0 < Y)
    (hQ : ∀ q ∈ Q, Y < q ∧ q ≤ Y+k) :
    (∑ T ∈ Q.powerset, ∏ q ∈ T, 1/((q:ℝ)*((q:ℝ)-1))) ≤
      Real.exp (1/(Y:ℝ)) := by
  rw [← Finset.prod_one_add]
  exact local_error_product_bound Q Y k hY hQ

/-- The enumerated positive multiples are exactly the filtered row
of positive differences. This validates the index convention even for
empty rows or a cutoff smaller than the modulus. -/
theorem multiple_row_eq_filter (w : ℕ → ℝ) (i h s : ℕ) (hs : 0 < s) :
    (∑ j ∈ Finset.range (h/s), w i * w (i+(j+1)*s)) =
      ∑ t ∈ (Finset.range h).filter (fun t => s ∣ t+1),
        w i * w (i+t+1) := by
  have hmulpos (j : ℕ) : 0 < (j+1)*s := Nat.mul_pos (by omega) hs
  refine Finset.sum_bij (fun j _ => (j+1)*s-1) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    have hm : (j+1)*s ≤ h :=
      (Nat.le_div_iff_mul_le hs).mp (by omega)
    have he : (j+1)*s-1+1 = (j+1)*s := by
      have hp := hmulpos j
      omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [he]
    exact ⟨j+1, Nat.mul_comm _ _⟩
  · intro j hj k hk he
    have hjp := hmulpos j
    have hkp := hmulpos k
    have hm : (j+1)*s = (k+1)*s := by omega
    have h := Nat.mul_right_cancel hs hm
    omega
  · intro t ht
    obtain ⟨htR,htD⟩ := Finset.mem_filter.mp ht
    have ht' := Finset.mem_range.mp htR
    have hm := (Nat.dvd_iff_div_mul_eq (t+1) s).mp htD
    have hk : 0 < (t+1)/s := by
      apply Nat.pos_of_ne_zero
      intro hzero
      rw [hzero,zero_mul] at hm
      exact Nat.succ_ne_zero t hm.symm
    have hk' : (t+1)/s ≤ h/s :=
      Nat.div_le_div_right (by omega)
    refine ⟨(t+1)/s-1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [show (t+1)/s-1+1 = (t+1)/s by omega, hm]
    omega
  · intro j hj
    have hp := hmulpos j
    have he : (j+1)*s-1+1 = (j+1)*s := by omega
    rw [show i+((j+1)*s-1)+1 = i+(j+1)*s by omega]

theorem multiplePairs_eq_filter (w : ℕ → ℝ) (h s : ℕ) (hs : 0 < s) :
    multiplePairs w h s =
      ∑ i ∈ Finset.range h,
        ∑ t ∈ (Finset.range (h-1-i)).filter (fun t => s ∣ t+1),
          w i * w (i+t+1) := by
  unfold multiplePairs
  apply Finset.sum_congr rfl
  intro i _
  exact multiple_row_eq_filter w i (h-1-i) s hs

/-- Reorder the entire finite divisor expansion: a coefficient c(s)
contributes precisely at the pairs whose positive difference it divides.
This bridges the previously proved budget to a pointwise correlation
majorant expressed as a divisor sum. -/
theorem divisor_expansion_pairs (w : ℕ → ℝ) (h : ℕ) (S : Finset ℕ)
    (c : ℕ → ℝ) (hs : ∀ s ∈ S, 0 < s) :
    (∑ i ∈ Finset.range h, ∑ t ∈ Finset.range (h-1-i),
      (w i * w (i+t+1)) * (∑ s ∈ S.filter (fun s => s ∣ t+1), c s)) =
      ∑ s ∈ S, c s * multiplePairs w h s := by
  classical
  calc
    _ = ∑ i ∈ Finset.range h, ∑ t ∈ Finset.range (h-1-i),
          ∑ s ∈ S, if s ∣ t+1 then c s * (w i * w (i+t+1)) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hd : s ∣ t+1 <;> simp [hd,mul_comm]
    _ = ∑ s ∈ S, c s * multiplePairs w h s := by
      calc
        _ = ∑ i ∈ Finset.range h, ∑ s ∈ S,
            ∑ t ∈ Finset.range (h-1-i),
              if s ∣ t+1 then c s * (w i * w (i+t+1)) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s hsm
          rw [multiplePairs_eq_filter w h s (hs s hsm), Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum, Finset.sum_filter]

/-- Direct pointwise-divisor correlation budget, in the form required
by the finite random-sieve second moment. -/
theorem divisor_correlation_bound (w : ℕ → ℝ) (h : ℕ) (S : Finset ℕ)
    (c : ℕ → ℝ) (hw : Antitone w) (hn : ∀ i, 0 ≤ w i)
    (hs : ∀ s ∈ S, 0 < s) (hc : ∀ s ∈ S, 0 ≤ c s) :
    (∑ i ∈ Finset.range h, ∑ t ∈ Finset.range (h-1-i),
      (w i * w (i+t+1)) * (∑ s ∈ S.filter (fun s => s ∣ t+1), c s)) ≤
        (∑ s ∈ S, c s / (s : ℝ)) * allPairs w h := by
  rw [divisor_expansion_pairs w h S c hs]
  exact divisor_budget w h S c hw hn hs hc

/-- Divisibility by a product of distinct primes is equivalent to
divisibility by every member. This is the exact arithmetic bridge
needed for the powerset expansion of the correlation kernel. -/
theorem prime_prod_dvd_iff (T : Finset ℕ) (n : ℕ)
    (hp : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p) ∣ n ↔ ∀ p ∈ T, p ∣ n := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hnot ih =>
    have hp' : p.Prime := hp p (Finset.mem_insert_self _ _)
    have hT : ∀ q ∈ T, q.Prime := fun q hq =>
      hp q (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ T, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hp' (hT q hq)).mpr
        (fun he => hnot (he ▸ hq))
    rw [Finset.prod_insert hnot]
    constructor
    · intro h q hq
      rcases Finset.mem_insert.mp hq with he | hq'
      · subst q
        exact dvd_trans (dvd_mul_right p _) h
      · exact (ih hT).mp (dvd_trans (dvd_mul_left _ p) h) q hq'
    · intro h
      exact hc.mul_dvd_of_dvd_of_dvd
        (h p (Finset.mem_insert_self _ _))
        ((ih hT).mpr (fun q hq => h q (Finset.mem_insert_of_mem hq)))

/-- Reindex the powerset of divisors without requiring an injective
map from subsets to natural numbers. -/
theorem divisor_powerset_filter (Q : Finset ℕ) (n : ℕ)
    (hp : ∀ p ∈ Q, p.Prime) :
    (Q.filter (fun p => p ∣ n)).powerset =
      Q.powerset.filter (fun T => (∏ p ∈ T, p) ∣ n) := by
  classical
  ext T
  simp only [Finset.mem_powerset, Finset.mem_filter]
  constructor
  · intro h
    have hsub : T ⊆ Q := fun p hpt => (Finset.mem_filter.mp (h hpt)).1
    exact ⟨hsub,(prime_prod_dvd_iff T n (fun p hpt => hp p (hsub hpt))).mpr
      (fun p hpt => (Finset.mem_filter.mp (h hpt)).2)⟩
  · rintro ⟨hsub,hd⟩ p hpt
    exact Finset.mem_filter.mpr ⟨hsub hpt,
      (prime_prod_dvd_iff T n (fun q hqt => hp q (hsub hqt))).mp hd p hpt⟩

/-- Exact finite local-factor expansion, indexed by prime subsets.
The empty subset contributes one; no distributional approximation
or cutoff assumption is needed. -/
theorem prime_correlation_expansion (Q : Finset ℕ) (n : ℕ)
    (c : ℕ → ℝ) (hp : ∀ p ∈ Q, p.Prime) :
    (∏ p ∈ Q.filter (fun p => p ∣ n), (1+c p)) =
      ∑ T ∈ Q.powerset.filter (fun T => (∏ p ∈ T, p) ∣ n),
        ∏ p ∈ T, c p := by
  rw [Finset.prod_one_add, divisor_powerset_filter Q n hp]

/-- Indexed divisor budget: repeated moduli are allowed. This avoids
a needless uniqueness-of-factorization obligation when applying
the weighted bound to subsets of primes. -/
theorem indexed_divisor_budget {ι : Type*} (S : Finset ι)
    (w : ℕ → ℝ) (h : ℕ) (m : ι → ℕ) (c : ι → ℝ)
    (hw : Antitone w) (hn : ∀ i, 0 ≤ w i)
    (hm : ∀ a ∈ S, 0 < m a) (hc : ∀ a ∈ S, 0 ≤ c a) :
    (∑ a ∈ S, c a * multiplePairs w h (m a)) ≤
      (∑ a ∈ S, c a / (m a : ℝ)) * allPairs w h := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a ha
  have hs : 0 < (m a : ℝ) := by exact_mod_cast hm a ha
  have hb := multiplePairs_mul_le w h (m a) hw hn (hm a ha)
  have hd : multiplePairs w h (m a) ≤ allPairs w h / (m a : ℝ) :=
    (le_div_iff₀ hs).2 (by simpa only [mul_comm] using hb)
  calc
    _ ≤ c a * (allPairs w h / (m a : ℝ)) :=
      mul_le_mul_of_nonneg_left hd (hc a ha)
    _ = _ := by ring

theorem indexed_divisor_expansion {ι : Type*} (S : Finset ι)
    (w : ℕ → ℝ) (h : ℕ) (m : ι → ℕ) (c : ι → ℝ)
    (hs : ∀ s ∈ S, 0 < m s) :
    (∑ i ∈ Finset.range h, ∑ t ∈ Finset.range (h-1-i),
      (w i * w (i+t+1)) * (∑ s ∈ S.filter (fun s => m s ∣ t+1), c s)) =
      ∑ s ∈ S, c s * multiplePairs w h (m s) := by
  classical
  calc
    _ = ∑ i ∈ Finset.range h, ∑ t ∈ Finset.range (h-1-i),
          ∑ s ∈ S, if m s ∣ t+1 then c s * (w i * w (i+t+1)) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hd : m s ∣ t+1 <;> simp [hd,mul_comm]
    _ = ∑ s ∈ S, c s * multiplePairs w h (m s) := by
      calc
        _ = ∑ i ∈ Finset.range h, ∑ s ∈ S,
            ∑ t ∈ Finset.range (h-1-i),
              if m s ∣ t+1 then c s * (w i * w (i+t+1)) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s hsm
          rw [multiplePairs_eq_filter w h (m s) (hs s hsm), Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum, Finset.sum_filter]

/-- Factor the coefficient divided by its modulus into local Euler factors. -/
theorem subset_coefficient_div (T : Finset ℕ) :
    (∏ p ∈ T, 1/((p:ℝ)-1)) / ((∏ p ∈ T, p : ℕ) : ℝ) =
      ∏ p ∈ T, 1/((p:ℝ)*((p:ℝ)-1)) := by
  rw [Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p _
  calc
    1/((p:ℝ)-1)/(p:ℝ) = 1/(((p:ℝ)-1)*(p:ℝ)) := div_div_eq_div_mul _ _ _
    _ = _ := by rw [mul_comm ((p:ℝ)-1) (p:ℝ)]

/-- Complete deterministic weighted prime-correlation budget. -/
theorem weighted_prime_correlation_bound (Q : Finset ℕ) (Y k h : ℕ)
    (hY : 0 < Y) (hQ : ∀ q ∈ Q, Y < q ∧ q ≤ Y+k)
    (hp : ∀ p ∈ Q, p.Prime)
    (w : ℕ → ℝ) (hw : Antitone w) (hn : ∀ i, 0 ≤ w i) :
    (∑ i ∈ Finset.range h, ∑ t ∈ Finset.range (h-1-i),
      (w i * w (i+t+1)) *
        (∏ p ∈ Q.filter (fun p => p ∣ t+1), (1+1/((p:ℝ)-1)))) ≤
      Real.exp (1/(Y:ℝ)) * allPairs w h := by
  classical
  let m : Finset ℕ → ℕ := fun T => ∏ p ∈ T, p
  let c : Finset ℕ → ℝ := fun T => ∏ p ∈ T, 1/((p:ℝ)-1)
  have hm (T : Finset ℕ) (hT : T ∈ Q.powerset) : 0 < m T := by
    unfold m
    apply Finset.prod_pos
    intro p hpT
    exact (hp p (Finset.mem_powerset.mp hT hpT)).pos
  have hc (T : Finset ℕ) (hT : T ∈ Q.powerset) : 0 ≤ c T := by
    unfold c
    apply Finset.prod_nonneg
    intro p hpT
    have hpp : (1:ℝ) < p := by
      exact_mod_cast (hp p (Finset.mem_powerset.mp hT hpT)).one_lt
    positivity
  calc
    _ = ∑ i ∈ Finset.range h, ∑ t ∈ Finset.range (h-1-i),
          (w i * w (i+t+1)) *
            (∑ T ∈ Q.powerset.filter (fun T => m T ∣ t+1), c T) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro t _
      rw [prime_correlation_expansion Q (t+1) (fun p => 1/((p:ℝ)-1)) hp]
    _ = ∑ T ∈ Q.powerset, c T * multiplePairs w h (m T) :=
      indexed_divisor_expansion Q.powerset w h m c hm
    _ ≤ (∑ T ∈ Q.powerset, c T / (m T : ℝ)) * allPairs w h :=
      indexed_divisor_budget Q.powerset w h m c hw hn hm hc
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (allPairs_nonneg w h hn)
      calc
        _ = ∑ T ∈ Q.powerset, ∏ p ∈ T, 1/((p:ℝ)*((p:ℝ)-1)) :=
          Finset.sum_congr rfl (fun T _ => subset_coefficient_div T)
        _ ≤ _ := local_error_powerset_bound Q Y k hY hQ

end Erdos460.WeightedDivisorBudget

#print axioms Erdos460.WeightedDivisorBudget.allPairs_nonneg
#print axioms Erdos460.WeightedDivisorBudget.multiplePairs_mul_le
#print axioms Erdos460.WeightedDivisorBudget.divisor_budget
#print axioms Erdos460.WeightedDivisorBudget.divisor_budget_of_sum_le

#print axioms Erdos460.WeightedDivisorBudget.reciprocal_tail_interval
#print axioms Erdos460.WeightedDivisorBudget.local_error_product_bound
#print axioms Erdos460.WeightedDivisorBudget.local_error_powerset_bound

#print axioms Erdos460.WeightedDivisorBudget.multiple_row_eq_filter
#print axioms Erdos460.WeightedDivisorBudget.multiplePairs_eq_filter
#print axioms Erdos460.WeightedDivisorBudget.divisor_expansion_pairs
#print axioms Erdos460.WeightedDivisorBudget.divisor_correlation_bound

#print axioms Erdos460.WeightedDivisorBudget.prime_prod_dvd_iff
#print axioms Erdos460.WeightedDivisorBudget.divisor_powerset_filter
#print axioms Erdos460.WeightedDivisorBudget.prime_correlation_expansion
#print axioms Erdos460.WeightedDivisorBudget.indexed_divisor_budget

#print axioms Erdos460.WeightedDivisorBudget.indexed_divisor_expansion
#print axioms Erdos460.WeightedDivisorBudget.subset_coefficient_div
#print axioms Erdos460.WeightedDivisorBudget.weighted_prime_correlation_bound
