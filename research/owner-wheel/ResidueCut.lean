import GlobalCharge
import Mathlib.Data.Nat.Factorization.Basic

set_option warningAsError true
namespace Erdos460.HalfRough
open scoped BigOperators

/-- First odd nonnegative residue congruent to n modulo an odd prime. -/
def firstOdd (n p : ℕ) : ℕ :=
  if (n % p) % 2 = 1 then n % p else n % p + p

def residueTarget (n p : ℕ) : ℕ := firstOdd n p + 2*p

theorem selected_anchor_coprime {n b : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (hb : B b) : Nat.Coprime (n-b) n := by
  have h := (hG b).mp hb
  simpa only [Nat.sub_zero] using h.2.2 0 h.1 (Or.inr ⟨rfl,rfl⟩)

/-- In the quarter-rough regime the real owner is the FIRST odd residue,
not an arbitrary representative of its congruence class. -/
theorem quarter_owner_firstOdd {n b p : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (he : n % 2 = 0) (hb : B b)
    (h : OwnerTarget n b p) (hhalf : 2*b < b+2*p) :
    b = firstOdd n p := by
  obtain ⟨hp,hbpos,han,hpd,_⟩ := h
  have hc := selected_anchor_coprime hG hb
  have hn₂ : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr he
  have hnb₂ : ¬ 2 ∣ n-b := by
    intro hd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,hd,hn₂⟩) hc
  have hbo : b % 2 = 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hnb₂
    omega
  have hp2 : p ≠ 2 := by
    intro eq
    exact hnb₂ (eq ▸ hpd)
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two hp2
  have hmod : n % p = b % p := by
    calc
      n % p = ((n-b)+b) % p := by congr 1; omega
      _ = b % p := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hpd, zero_add, Nat.mod_mod]
  by_cases hbp : b < p
  · have hr : n % p = b := hmod.trans (Nat.mod_eq_of_lt hbp)
    rw [firstOdd, hr, if_pos hbo]
  · have hdiff : b-p < p := by omega
    have hrb : b % p = b-p := by
      calc
        b % p = ((b-p)+p) % p := by congr 1; omega
        _ = b-p := by
          rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hdiff]
    have hr := hmod.trans hrb
    have hEven : (b-p) % 2 = 0 := by omega
    rw [firstOdd, hr, if_neg (by omega : ¬ (b-p) % 2 = 1)]
    omega

/-- Pure arithmetic possible rows: no selected-set predicate occurs. -/
def ResidueRow (n L U p : ℕ) : Prop :=
  OwnerTarget n (firstOdd n p) p ∧
  Nat.Coprime (n-firstOdd n p) n ∧
  L ≤ residueTarget n p ∧ residueTarget n p ≤ U ∧
  2*firstOdd n p < residueTarget n p

noncomputable def residuePool (n L U : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (U+1)).filter (ResidueRow n L U)

/-- The omitted set is exactly the target image of the active part of an
arithmetic residue pool. The same n, convention and strict cutoff are kept. -/
theorem rejected_iff_residue_live {n a Y L U : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (he : n % 2 = 0)
    (hcap : ∀ p, p.Prime → p ∣ n → p ≤ Y)
    (hL : L ≤ a) (hU : a ≤ U) (ha : 8 ≤ a) (han : a < n)
    (hq : Quarter n a) (hY : 3*Y < a) :
    ¬ B a ↔ ∃ p ∈ residuePool n L U,
      residueTarget n p = a ∧ B (firstOdd n p) := by
  classical
  constructor
  · intro hno
    obtain ⟨b,p,hb,ho,heq,hh⟩ :=
      (primorial_owner_transfer hG he ha han hq hcap hY).mp hno
    have hf := quarter_owner_firstOdd hG he hb ho (by omega)
    have ht : residueTarget n p = a := by
      unfold residueTarget
      omega
    have hp : p ∈ residuePool n L U := by
      unfold residuePool
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega,?_⟩
      unfold ResidueRow
      rw [ht, ← hf]
      exact ⟨ho, selected_anchor_coprime hG hb,hL,hU,hh⟩
    exact ⟨p,hp,ht,hf ▸ hb⟩
  · rintro ⟨p,hp,ht,hb⟩
    have hr : ResidueRow n L U p := by
      unfold residuePool at hp
      exact (Finset.mem_filter.mp hp).2
    exact (primorial_owner_transfer hG he ha han hq hcap hY).mpr
      ⟨firstOdd n p,p,hb,hr.1,by simpa only [residueTarget] using ht.symm,
        ht ▸ hr.2.2.2.2⟩

/-- Every quarter candidate outside the arithmetic image is forced, even
without replaying the greedy scan. -/
theorem residue_cut_forced {n a Y L U : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (he : n % 2 = 0)
    (hcap : ∀ p, p.Prime → p ∣ n → p ≤ Y)
    (hL : L ≤ a) (hU : a ≤ U) (ha : 8 ≤ a) (han : a < n)
    (hq : Quarter n a) (hY : 3*Y < a)
    (hfree : a ∉ (residuePool n L U).image (residueTarget n)) : B a := by
  classical
  by_contra hno
  obtain ⟨p,hp,ht,_⟩ :=
    (rejected_iff_residue_live hG he hcap hL hU ha han hq hY).mp hno
  exact hfree (Finset.mem_image.mpr ⟨p,hp,ht⟩)

/-- Weighted cut, counting distinct targets instead of charging every prime. -/
theorem residue_cut_weight {n Y L U : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (he : n % 2 = 0)
    (hcap : ∀ p, p.Prime → p ∣ n → p ≤ Y)
    (A : Finset ℕ)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧ 8 ≤ a ∧ a < n ∧
      Quarter n a ∧ 3*Y < a) [DecidablePred B] :
    (∑ a ∈ A.filter (fun a => a ∉ (residuePool n L U).image (residueTarget n)),
      (1 : ℚ) / a) ≤ ∑ a ∈ A.filter B, (1 : ℚ) / a := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨hm,hfree⟩ := Finset.mem_filter.mp ha
    obtain ⟨hl,hu,h8,han,hq,hy⟩ := hA a hm
    exact Finset.mem_filter.mpr ⟨hm,residue_cut_forced hG he hcap hl hu h8 han hq hy hfree⟩
  · intro a _ _
    exact div_nonneg (by norm_num) (by exact_mod_cast Nat.zero_le a)

/-- All distinct witness primes billed to an owner spend its actual integer
factorization budget, not an independent budget per row. -/
theorem owner_prime_product_dvd {n b : ℕ} (P : Finset ℕ) (hb : b < n)
    (hP : ∀ p ∈ P, OwnerTarget n b p) : (∏ p ∈ P, p) ∣ n-b := by
  have hs : P ⊆ (n-b).primeFactors := by
    intro p hp
    have h := hP p hp
    exact Nat.mem_primeFactors.mpr ⟨h.1,h.2.2.2.1,by omega⟩
  exact (Finset.prod_dvd_prod_of_subset P _ (fun p => p) hs).trans
    (Nat.prod_primeFactors_dvd _)

theorem owner_prime_power_le {n b Q : ℕ} (P : Finset ℕ) (hb : b < n)
    (hP : ∀ p ∈ P, OwnerTarget n b p) (hQ : ∀ p ∈ P, Q ≤ p) :
    Q^P.card ≤ n-b := by
  calc
    Q^P.card = ∏ _p ∈ P, Q := by simp
    _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod' hQ
    _ ≤ n-b := Nat.le_of_dvd (by omega) (owner_prime_product_dvd P hb hP)

theorem owner_height_card_lt {n b Q K : ℕ} (P : Finset ℕ)
    (hb : 0 < b) (hbn : b < n) (hQ : 1 < Q) (hh : n ≤ Q^K)
    (hP : ∀ p ∈ P, OwnerTarget n b p) (hlo : ∀ p ∈ P, Q ≤ p) :
    P.card < K := by
  by_contra! hk
  have hpow := Nat.pow_le_pow_right (show 0 < Q by omega) hk
  have h := owner_prime_power_le P hbn hP hlo
  omega

/-- Joint finite capacity: residue spacing AND factorization height.
Neither the wheel constraint nor the logarithmic budget is discarded. -/
theorem owner_joint_capacity {n b L U Q K : ℕ} (P : Finset ℕ)
    (hb : 0 < b) (hbn : b < n) (hQ : 1 < Q) (hh : n ≤ Q^K)
    (hn : 3 ∣ n) (hb3 : ¬ 3 ∣ b)
    (hP : ∀ p ∈ P, OwnerTarget n b p ∧ Q ≤ p ∧
      L ≤ b+2*p ∧ b+2*p ≤ U ∧ 12 ≤ b+2*p) :
    P.card ≤ min ((U-L)/12+1) (K-1) := by
  have hK := owner_height_card_lt P hb hbn hQ hh
    (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2.1)
  have hs := owner_interval_capacity (P.image (fun p => b+2*p)) hn hb3 (by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨ho,_,hl,hu,h12⟩ := hP p hp
    exact ⟨hl,hu,h12,p,ho,rfl⟩)
  rw [Finset.card_image_of_injective _ (by
    intro p r h
    change b+2*p = b+2*r at h
    omega)] at hs
  exact le_min hs (by omega)

/-- The joint capacity prices the reciprocal fibre using its strict
minimum target offset, and the actual owner's half-scale constraint. -/
theorem owner_joint_weight {n b L U Q K : ℕ} (P : Finset ℕ)
    (hb : 0 < b) (hbn : b < n) (hQ : 1 < Q) (hh : n ≤ Q^K)
    (hn : 3 ∣ n) (hb3 : ¬ 3 ∣ b)
    (hP : ∀ p ∈ P, OwnerTarget n b p ∧ Q ≤ p ∧
      L ≤ b+2*p ∧ b+2*p ≤ U ∧ 12 ≤ b+2*p ∧ 2*b < b+2*p) :
    (∑ p ∈ P, (1 : ℚ)/(b+2*p : ℕ)) ≤
      ((min ((U-L)/12+1) (K-1) : ℕ) : ℚ) / (max L (2*b) : ℕ) := by
  have hcap := owner_joint_capacity P hb hbn hQ hh hn hb3 (fun p hp => by
    obtain ⟨ho,hq,hl,hu,h12,_⟩ := hP p hp
    exact ⟨ho,hq,hl,hu,h12⟩)
  have hpos : 0 < max L (2*b) := by omega
  calc
    _ ≤ ∑ _p ∈ P, (1 : ℚ) / (max L (2*b) : ℕ) := by
      apply Finset.sum_le_sum
      intro p hp
      apply one_div_le_one_div_of_le
      · exact_mod_cast hpos
      · exact_mod_cast max_le (hP p hp).2.2.1 (by have := (hP p hp).2.2.2.2.2; omega)
    _ = (P.card : ℚ) / (max L (2*b) : ℕ) := by simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right
      · exact_mod_cast hcap
      · exact_mod_cast Nat.zero_le (max L (2*b))

#print axioms selected_anchor_coprime
#print axioms quarter_owner_firstOdd
#print axioms rejected_iff_residue_live
#print axioms residue_cut_forced
#print axioms residue_cut_weight
#print axioms owner_prime_product_dvd
#print axioms owner_prime_power_le
#print axioms owner_height_card_lt
#print axioms owner_joint_capacity
#print axioms owner_joint_weight

noncomputable def liveResiduePool (n L U : ℕ) (B : ℕ → Prop) [DecidablePred B] : Finset ℕ :=
  (residuePool n L U).filter (fun p => B (firstOdd n p))

/-- Summing actual omitted offsets never charges a target twice, even if
it has several possible live witness primes. -/
theorem rejected_weight_le_live_pool {n Y L U : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (he : n % 2 = 0)
    (hcap : ∀ p, p.Prime → p ∣ n → p ≤ Y)
    (A : Finset ℕ)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧ 8 ≤ a ∧ a < n ∧
      Quarter n a ∧ 3*Y < a) [DecidablePred B] :
    (∑ a ∈ A.filter (fun a => ¬ B a), (1 : ℚ)/a) ≤
      ∑ p ∈ liveResiduePool n L U B, (1 : ℚ)/(residueTarget n p) := by
  classical
  calc
    _ ≤ ∑ a ∈ (liveResiduePool n L U B).image (residueTarget n), (1 : ℚ)/a := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨hm,hno⟩ := Finset.mem_filter.mp ha
        obtain ⟨hl,hu,h8,han,hq,hy⟩ := hA a hm
        obtain ⟨p,hp,ht,hb⟩ :=
          (rejected_iff_residue_live hG he hcap hl hu h8 han hq hy).mp hno
        apply Finset.mem_image.mpr
        refine ⟨p,?_,ht⟩
        unfold liveResiduePool
        exact Finset.mem_filter.mpr ⟨hp,hb⟩
      · intro a _ _
        exact div_nonneg (by norm_num) (by exact_mod_cast Nat.zero_le a)
    _ ≤ _ := Finset.sum_image_le_of_nonneg (fun a _ =>
      div_nonneg (by norm_num) (by exact_mod_cast Nat.zero_le a))

theorem owner_target_quarter_prime {n b p : ℕ} (h : OwnerTarget n b p) :
    b+2*p < 4*p := by
  have hd := Nat.dvd_sub h.2.2.2.1 (dvd_mul_left p 2)
  rw [show n-b=(n-(b+2*p))+2*p by have := h.2.2.1; omega,
    Nat.add_sub_cancel] at hd
  exact h.2.2.2.2 p h.1 hd

/-- Partition the actual live prime pool by owner, and pay each fibre out
of its own integer height and wheel budget. This is an aggregate bound,
not the sum of independent per-row copies of the same factor budget. -/
theorem live_pool_owner_budget {n L U K : ℕ} {B : ℕ → Prop}
    (hn : 3 ∣ n) (hL : 12 ≤ L) (hh : n ≤ (L/4+1)^K) [DecidablePred B] :
    (∑ p ∈ liveResiduePool n L U B, (1 : ℚ)/(residueTarget n p)) ≤
      ∑ b ∈ (liveResiduePool n L U B).image (firstOdd n),
        ((min ((U-L)/12+1) (K-1) : ℕ) : ℚ) / (max L (2*b) : ℕ) := by
  classical
  let P := liveResiduePool n L U B
  have hP (p : ℕ) (hp : p ∈ P) : ResidueRow n L U p ∧ B (firstOdd n p) := by
    change p ∈ liveResiduePool n L U B at hp
    unfold liveResiduePool at hp
    obtain ⟨hp,hb⟩ := Finset.mem_filter.mp hp
    unfold residuePool at hp
    exact ⟨(Finset.mem_filter.mp hp).2,hb⟩
  change (∑ p ∈ P, (1 : ℚ)/(residueTarget n p)) ≤
    ∑ b ∈ P.image (firstOdd n),
      ((min ((U-L)/12+1) (K-1) : ℕ) : ℚ) / (max L (2*b) : ℕ)
  rw [← Finset.sum_fiberwise_of_maps_to (s := P) (t := P.image (firstOdd n))
    (g := firstOdd n) (fun p hp => Finset.mem_image.mpr ⟨p,hp,rfl⟩)
    (fun p => (1 : ℚ)/(residueTarget n p))]
  apply Finset.sum_le_sum
  intro b hb
  obtain ⟨p,hp,heq⟩ := Finset.mem_image.mp hb
  have hr := (hP p hp).1
  have hbpos : 0 < b := heq ▸ hr.1.2.1
  have hbn : b < n := by
    have ht := hr.1.2.2.1
    omega
  have hc : Nat.Coprime (n-b) n := heq ▸ hr.2.1
  have hb3 : ¬ 3 ∣ b := by
    intro h3
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨3,by decide,Nat.dvd_sub hn h3,hn⟩) hc
  calc
    _ = ∑ r ∈ P.filter (fun r => firstOdd n r = b), (1 : ℚ)/(b+2*r : ℕ) := by
      apply Finset.sum_congr rfl
      intro r hmem
      have h := (Finset.mem_filter.mp hmem).2
      simp only [residueTarget,h]
    _ ≤ _ := owner_joint_weight _ hbpos hbn (by omega) hh hn hb3 (by
      intro r hmem
      obtain ⟨hrmem,he⟩ := Finset.mem_filter.mp hmem
      have hrow := (hP r hrmem).1
      unfold ResidueRow residueTarget at hrow
      rw [he] at hrow
      obtain ⟨ho,_,hl,hu,hhalf⟩ := hrow
      have hq := owner_target_quarter_prime ho
      exact ⟨ho,by omega,hl,hu,by omega,hhalf⟩)

/-- No independent choice of n in the capacity and omitted mass. -/
theorem rejected_weight_le_owner_joint_budget {n Y L U K : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (he : n % 2 = 0)
    (hn : 3 ∣ n) (hL : 12 ≤ L) (hh : n ≤ (L/4+1)^K)
    (hcap : ∀ p, p.Prime → p ∣ n → p ≤ Y) (A : Finset ℕ)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧ 8 ≤ a ∧ a < n ∧
      Quarter n a ∧ 3*Y < a) [DecidablePred B] :
    (∑ a ∈ A.filter (fun a => ¬ B a), (1 : ℚ)/a) ≤
      ∑ b ∈ (liveResiduePool n L U B).image (firstOdd n),
        ((min ((U-L)/12+1) (K-1) : ℕ) : ℚ) / (max L (2*b) : ℕ) :=
  (rejected_weight_le_live_pool hG he hcap A hA).trans
    (live_pool_owner_budget hn hL hh)

#print axioms rejected_weight_le_live_pool
#print axioms owner_target_quarter_prime
#print axioms live_pool_owner_budget
#print axioms rejected_weight_le_owner_joint_budget


/-- Deep factors exclude every earlier active offset (including zero),
with no assumption on the anchor convention. -/
theorem deep_forced {anchor : Bool} {n a F : ℕ} {B : ℕ → Prop}
    (hG : Greedy anchor n B) (ha : 0 < a) (han : a < n) (hF : 1 ≤ F)
    (hdeep : ∀ p, p.Prime → p ∣ n-a → F*a < p) : B a := by
  apply (hG a).mpr
  refine ⟨ha,han,?_⟩
  intro b hb hactive
  by_contra hc
  obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hd := Nat.dvd_sub hpb hpa
  rw [show (n-b)-(n-a)=a-b by omega] at hd
  have hle := Nat.le_of_dvd (show 0 < a-b by omega) hd
  have hmul : a ≤ F*a := by
    simpa only [one_mul] using Nat.mul_le_mul_right a hF
  have := hdeep p hp hpa
  omega

def strictWeight (n : ℕ) (B : ℕ → Prop) [DecidablePred B] : ℚ :=
  ∑ a ∈ (Finset.range n).filter B, (1 : ℚ)/a

/-- Selected lower marks and forced deep upper marks contribute to ONE
strict sum at ONE endpoint. No independent selection of subsequences. -/
theorem joint_lower_deep_le_full {anchor : Bool} {n U F : ℕ}
    {B : ℕ → Prop} (hG : Greedy anchor n B) (hF : 1 ≤ F)
    (A D : Finset ℕ) (hA : ∀ a ∈ A, a ≤ U)
    (hD : ∀ d ∈ D, 0 < d ∧ d < n ∧ U < d ∧ d*d < n ∧
      ∀ p, p.Prime → p ∣ n-d → F*d < p) [DecidablePred B] :
    (∑ a ∈ A.filter B, (1 : ℚ)/a) + (∑ d ∈ D, (1 : ℚ)/d) ≤
      strictWeight n B := by
  have hdis : Disjoint (A.filter B) D := Finset.disjoint_left.mpr (by
    intro a ha hd
    have := hA a (Finset.mem_filter.mp ha).1
    have := (hD a hd).2.2.1
    omega)
  rw [← Finset.sum_union hdis]
  unfold strictWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | hd
    · have hb := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hG a).mp hb).2.1,hb⟩
    · obtain ⟨hpos,hn,_,_,hdeep⟩ := hD a hd
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hn,deep_forced hG hpos hn hF hdeep⟩
  · intro a _ _
    exact div_nonneg (by norm_num) (by exact_mod_cast Nat.zero_le a)

/-- An arithmetic lower cut plus deep upper mass is a direct lower bound
for the full sum. This bypasses any assumed error asymptotic in #95. -/
theorem joint_residue_cut_deep_le_full {n Y L U F : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (he : n % 2 = 0) (hF : 1 ≤ F)
    (hcap : ∀ p, p.Prime → p ∣ n → p ≤ Y)
    (A D : Finset ℕ)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧ 8 ≤ a ∧ a < n ∧
      Quarter n a ∧ 3*Y < a)
    (hD : ∀ d ∈ D, 0 < d ∧ d < n ∧ U < d ∧ d*d < n ∧
      ∀ p, p.Prime → p ∣ n-d → F*d < p) [DecidablePred B] :
    (∑ a ∈ A.filter (fun a => a ∉ (residuePool n L U).image (residueTarget n)),
      (1 : ℚ)/a) + (∑ d ∈ D, (1 : ℚ)/d) ≤ strictWeight n B :=
  (add_le_add (residue_cut_weight hG he hcap A hA) le_rfl).trans
    (joint_lower_deep_le_full hG hF A D (fun a ha => (hA a ha).2.1) hD)

/-- Explicit height-budgeted lower+deep bridge, with the cost of omitted
lower candidates on the RHS and the same full strict weight. -/
theorem joint_lower_deep_owner_budget {n Y L U F K : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (he : n % 2 = 0) (hF : 1 ≤ F)
    (hn : 3 ∣ n) (hL : 12 ≤ L) (hh : n ≤ (L/4+1)^K)
    (hcap : ∀ p, p.Prime → p ∣ n → p ≤ Y) (A D : Finset ℕ)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧ 8 ≤ a ∧ a < n ∧
      Quarter n a ∧ 3*Y < a)
    (hD : ∀ d ∈ D, 0 < d ∧ d < n ∧ U < d ∧ d*d < n ∧
      ∀ p, p.Prime → p ∣ n-d → F*d < p) [DecidablePred B] :
    (∑ a ∈ A, (1 : ℚ)/a) + (∑ d ∈ D, (1 : ℚ)/d) ≤ strictWeight n B +
      ∑ b ∈ (liveResiduePool n L U B).image (firstOdd n),
        ((min ((U-L)/12+1) (K-1) : ℕ) : ℚ) / (max L (2*b) : ℕ) := by
  have hlo := joint_lower_deep_le_full hG hF A D (fun a ha => (hA a ha).2.1) hD
  have homit := rejected_weight_le_owner_joint_budget hG he hn hL hh hcap A hA
  have hs := Finset.sum_filter_add_sum_filter_not A B (fun a => (1 : ℚ)/a)
  linarith

/-- A same-index lower bound transfers divergence. This is deliberately
an order lemma: its hypotheses do not assert a sieve estimate. -/
theorem same_index_divergence_transfer (lo deep full : ℕ → ℚ)
    (hpoint : ∀ i, lo i + deep i ≤ full i)
    (hjoint : ∀ C : ℚ, ∃ N : ℕ, ∀ i ≥ N, C < lo i + deep i) :
    ∀ C : ℚ, ∃ N : ℕ, ∀ i ≥ N, C < full i := by
  intro C
  obtain ⟨N,hN⟩ := hjoint C
  exact ⟨N,fun i hi => (hN i hi).trans_le (hpoint i)⟩

/-- The exact negation of eventual divergence uses a JOINT bounded
cofinal subsequence, not separately chosen low and deep subsequences. -/
theorem same_index_bounded_of_not_joint (lo deep : ℕ → ℚ)
    (h : ¬ ∀ C : ℚ, ∃ N : ℕ, ∀ i ≥ N, C < lo i + deep i) :
    ∃ C : ℚ, ∀ N : ℕ, ∃ i ≥ N, lo i + deep i ≤ C := by
  push Not at h
  exact h

#print axioms deep_forced
#print axioms joint_lower_deep_le_full
#print axioms joint_residue_cut_deep_le_full
#print axioms joint_lower_deep_owner_budget
#print axioms same_index_divergence_transfer
#print axioms same_index_bounded_of_not_joint

end Erdos460.HalfRough
