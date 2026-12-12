import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Basic.Real.Basic
import WheelShadow

/-! Exact reciprocal comparison with the Euler product of allowed OFFSET
primes. We never count prime labels of the selected translates as owners. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open scoped BigOperators
namespace Erdos460.Acquisition.OffsetEuler

noncomputable def support (n : ℕ) (S : ℕ → Prop) : Finset ℕ :=
  open Classical in (Finset.range n).filter (fun a => 0 < a ∧ S a)

noncomputable def prefixSet (n X : ℕ) (S : ℕ → Prop) : Finset ℕ :=
  (support n S).filter (fun a => a ≤ X)

noncomputable def tail (n X : ℕ) (S : ℕ → Prop) : Finset ℕ :=
  (support n S).filter (fun a => X < a)

noncomputable def mass (A : Finset ℕ) : ℝ := ∑ a ∈ A, (a : ℝ)⁻¹

noncomputable def cost (n : ℕ) (S : ℕ → Prop) : ℝ := mass (support n S)

noncomputable def invNat : ℕ →* ℝ where
  toFun a := (a : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [Nat.cast_mul, mul_comm]

def allowed (n X : ℕ) : Finset ℕ :=
  (Finset.range (X+1)).filter (fun p => p.Prime ∧ ¬ p ∣ n)

noncomputable def factorProduct (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1-(p : ℝ)⁻¹)⁻¹

/-- Exact transfer from the core rational sum, not a new cost convention. -/
theorem cost_eq_cast (n : ℕ) (S : ℕ → Prop) :
    cost n S = (greedyCost n S : ℝ) := by
  classical
  have hset : (greedySupport n S).toFinset = support n S := by
    simp [greedySupport, support, List.toFinset_filter, List.toFinset_range]
  have hn : (greedySupport n S).Nodup := (List.nodup_range).filter _
  unfold cost mass greedyCost harmonic
  rw [← hset, List.sum_toFinset _ hn]
  induction greedySupport n S with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_div, Rat.cast_one]
    rw [← ih]
    congr 1
    change (a : ℝ)⁻¹ = 1 / (((a : ℤ) : ℚ) : ℝ)
    push_cast
    rw [one_div]

/-- Anchor selection acts on offsets: every positive selected offset is
coprime to the endpoint itself. -/
theorem selected_offset_coprime {n a : ℕ} {S : ℕ → Prop}
    (hG : Greedy n S) (ha : S a) (hpos : 0 < a) : Nat.Coprime a n := by
  have hlt := ((hG a).mp ha).1
  have hz := greedy_zero hG (by omega)
  apply (coprime_iff_no_common_prime hpos).mpr
  intro p hp hpa hpn
  have hmark := Nat.dvd_sub hpn hpa
  exact Nat.not_coprime_of_dvd_of_dvd hp.1 hmark (by simpa using hpn)
    (greedy_pairwise hG ha hz (by omega))

/-- An arbitrary finite set of positive integers supported on a finite set
of primes has its full reciprocal mass bounded by the finite Euler product.
No summability over ALL positive integers is used. -/
theorem factored_mass_le_product (A P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hA : ∀ a ∈ A, a ∈ Nat.factoredNumbers P) :
    mass A ≤ factorProduct P := by
  classical
  have hnorm : ∀ {p : ℕ}, p.Prime → ‖invNat p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hnorm P).2
  have hpfilter : P.filter Nat.Prime = P := Finset.filter_eq_self.mpr hP
  rw [hpfilter] at h
  have hle := h.summable.sum_le_tsum (A.subtype (· ∈ Nat.factoredNumbers P))
    (fun i _ => by change 0 ≤ ((i.val : ℕ) : ℝ)⁻¹; positivity)
  rw [h.tsum_eq] at hle
  change (∑ i ∈ A.subtype (· ∈ Nat.factoredNumbers P), ((i.val : ℕ) : ℝ)⁻¹) ≤ factorProduct P at hle
  rwa [Finset.sum_subtype_of_mem (fun a : ℕ => (a : ℝ)⁻¹) hA] at hle

/-- The actual selected prefix lies in the multiplicative semigroup of
primes not dividing n and at most X. -/
theorem prefix_factored {n X : ℕ} {S : ℕ → Prop} (hG : Greedy n S)
    {a : ℕ} (ha : a ∈ prefixSet n X S) : a ∈ Nat.factoredNumbers (allowed n X) := by
  classical
  have h := Finset.mem_filter.mp ha
  have hh := (Finset.mem_filter.mp h.1).2
  have hc := selected_offset_coprime hG hh.2 hh.1
  apply Nat.mem_factoredNumbers_iff_forall_le.mpr
  refine ⟨by omega, ?_⟩
  intro p hpa hp hpd
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (by omega),hp,?_⟩
  intro hpn
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpd hpn hc

/-- Same-endpoint envelope for any n and any cutoff X, including X≥n. -/
theorem prefix_le_anchor_product {n X : ℕ} {S : ℕ → Prop} (hG : Greedy n S) :
    mass (prefixSet n X S) ≤ factorProduct (allowed n X) := by
  exact factored_mass_le_product _ _ (fun p hp => (Finset.mem_filter.mp hp).2.1)
    (fun _ ha => prefix_factored hG ha)

/-- A split of the actual sum, with no endpoint or denominator change. -/
theorem prefix_tail_eq (n X : ℕ) (S : ℕ → Prop) :
    mass (prefixSet n X S) + mass (tail n X S) = cost n S := by
  classical
  simp only [cost, mass, prefixSet, tail]
  simpa only [not_le] using Finset.sum_filter_add_sum_filter_not (support n S)
    (fun a => a ≤ X) (fun a : ℕ => (a : ℝ)⁻¹)

def largePrimes (M X : ℕ) : Finset ℕ :=
  (Finset.range (X+1)).filter (fun p => p.Prime ∧ M < p)

/-- Each Euler factor for a positive prime is at least one. -/
theorem factor_ge_one {p : ℕ} (hp : Nat.Prime p) :
    1 ≤ (1-(p : ℝ)⁻¹)⁻¹ := by
  have hi : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  apply (one_le_inv₀ (by linarith : 0 < 1-(p : ℝ)⁻¹)).mpr
  have : 0 ≤ (p : ℝ)⁻¹ := by positivity
  linarith

/-- The one-hole mask shrinks the allowed OFFSET prime alphabet to 3
and primes exceeding M. This is independent of the height of n. -/
theorem mask_allowed_subset {n M X : ℕ}
    (hm : ∀ q, Prime q → q ≤ M → q ≠ 3 → q ∣ n) :
    allowed n X ⊆ insert 3 (largePrimes M X) := by
  intro p hp
  obtain ⟨hpx,hpr,hn⟩ := Finset.mem_filter.mp hp
  by_cases he : p=3
  · simp [he]
  · apply Finset.mem_insert_of_mem
    refine Finset.mem_filter.mpr ⟨hpx,hpr,?_⟩
    by_contra h
    have hq : Prime p := ⟨hpr.one_lt, (Nat.prime_def.mp hpr).2⟩
    exact hn (hm p hq (by omega) he)

/-- Whole polynomial-window envelope. No claim about the tail after X. -/
theorem mask_prefix_product {n M X : ℕ} {S : ℕ → Prop}
    (hG : Greedy n S) (hM : 3 ≤ M)
    (hm : ∀ q, Prime q → q ≤ M → q ≠ 3 → q ∣ n) :
    mass (prefixSet n X S) ≤ (3/2 : ℝ)*factorProduct (largePrimes M X) := by
  have h := prefix_le_anchor_product (X := X) hG
  have h3 : 3 ∉ largePrimes M X := by
    intro he
    have := (Finset.mem_filter.mp he).2.2
    omega
  have hsub := mask_allowed_subset (X := X) hm
  have hp : factorProduct (allowed n X) ≤ factorProduct (insert 3 (largePrimes M X)) := by
    unfold factorProduct
    apply Finset.prod_le_prod_of_subset_of_one_le₀ hsub
    · intro p hp
      exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (factor_ge_one (Finset.mem_filter.mp hp).2.1)
    · intro p hp _
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact factor_ge_one (by decide)
      · exact factor_ge_one (Finset.mem_filter.mp hp).2.1
  apply le_trans h (le_trans hp ?_)
  unfold factorProduct
  rw [Finset.prod_insert h3]
  norm_num

/-- The original fixed-root endpoints inherit the envelope on the same n. -/
theorem locked_prefix_product {M X : ℕ} (hM : 3 ≤ M) :
    mass (prefixSet (lockedEndpoint M) X (selected (lockedEndpoint M))) ≤
      (3/2 : ℝ)*factorProduct (largePrimes M X) :=
  mask_prefix_product (selected_greedy _) hM (locked_endpoint_spec M).2.2

/-- Finite bridge: the Euler envelope and the residual full tail bound
 the exact original rational cost. -/
theorem mask_cost_tail_bound {n M X : ℕ} {S : ℕ → Prop}
    (hG : Greedy n S) (hM : 3 ≤ M)
    (hm : ∀ q, Prime q → q ≤ M → q ≠ 3 → q ∣ n) :
    (greedyCost n S : ℝ) ≤ (3/2 : ℝ)*factorProduct (largePrimes M X) + mass (tail n X S) := by
  rw [← cost_eq_cast, ← prefix_tail_eq n X S]
  exact add_le_add (mask_prefix_product (X := X) hG hM hm) le_rfl

theorem locked_cost_tail_bound {M X : ℕ} (hM : 3 ≤ M) :
    (greedyCost (lockedEndpoint M) (selected (lockedEndpoint M)) : ℝ) ≤
      (3/2 : ℝ)*factorProduct (largePrimes M X) +
      mass (tail (lockedEndpoint M) X (selected (lockedEndpoint M))) :=
  mask_cost_tail_bound (selected_greedy _) hM (locked_endpoint_spec M).2.2

/-- The residual is always bounded above by the actual complete sum. -/
theorem tail_le_cost (n X : ℕ) (S : ℕ → Prop) : mass (tail n X S) ≤ cost n S := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)

/-- Cofinal boundedness, rather than a stronger all-index bound. -/
def CofinalBound (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧ 3 ≤ M ∧ f M ≤ C

noncomputable def lockedCost (M : ℕ) : ℝ := cost (lockedEndpoint M) (selected (lockedEndpoint M))

noncomputable def lockedResidual (X : ℕ → ℕ) (M : ℕ) : ℝ :=
  mass (tail (lockedEndpoint M) (X M) (selected (lockedEndpoint M)))

/-- An envelope uniformly bounded on the retained indices lets us retire
the prefix without strengthening the bounded-subsequence quantifiers. -/
theorem locked_cofinal_iff {X : ℕ → ℕ} {B : ℝ}
    (hB : ∀ M, 3 ≤ M → factorProduct (largePrimes M (X M)) ≤ B) :
    CofinalBound lockedCost ↔ CofinalBound (lockedResidual X) := by
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,fun N => ?_⟩
    obtain ⟨M,hN,hM,hc⟩ := hC N
    exact ⟨M,hN,hM,le_trans (tail_le_cost _ _ _) hc⟩
  · rintro ⟨C,hC⟩
    refine ⟨(3/2 : ℝ)*B+C,fun N => ?_⟩
    obtain ⟨M,hN,hM,hc⟩ := hC N
    refine ⟨M,hN,hM,?_⟩
    have he := locked_cost_tail_bound (X := X M) hM
    rw [← cost_eq_cast] at he
    change lockedCost M ≤ (3/2 : ℝ)*factorProduct (largePrimes M (X M)) + lockedResidual X M at he
    exact le_trans he (add_le_add (mul_le_mul_of_nonneg_left (hB M hM) (by norm_num)) hc)

/-- A cofinal bound on the explicit original family negates the exact
all-endpoint rational divergence target of AcquisitionFixedPoint. -/
theorem locked_cofinal_refutes_divergence (h : CofinalBound lockedCost) : ¬ GreedyDivergence := by
  intro hG
  obtain ⟨C,hC⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_gt C
  obtain ⟨N,hN⟩ := hG k
  obtain ⟨M,hMN,_,hbound⟩ := hC N
  have hheight := (locked_endpoint_spec M).1
  have hrat := hN (lockedEndpoint M) (by omega) _ (selected_greedy _)
  have hreal : (k : ℝ) ≤ lockedCost M := by
    unfold lockedCost
    rw [cost_eq_cast]
    exact_mod_cast hrat
  linarith

#print axioms cost_eq_cast
#print axioms selected_offset_coprime
#print axioms factored_mass_le_product
#print axioms prefix_factored
#print axioms prefix_le_anchor_product
#print axioms prefix_tail_eq
#print axioms factor_ge_one
#print axioms mask_allowed_subset
#print axioms mask_prefix_product
#print axioms locked_prefix_product
#print axioms mask_cost_tail_bound
#print axioms locked_cost_tail_bound
#print axioms tail_le_cost
#print axioms locked_cofinal_iff
#print axioms locked_cofinal_refutes_divergence

end Erdos460.Acquisition.OffsetEuler
