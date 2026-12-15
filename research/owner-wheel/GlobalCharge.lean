import OwnerWheel
import Mathlib.Data.Finset.Card

set_option warningAsError true

namespace Erdos460.HalfRough

open scoped BigOperators

/-- A prime cannot be charged to two distinct selected owners, since selected
marks have coprime remainders. This does not say that an owner has only one
witness: the 19-primorial example with owner 31 shows the contrary. -/
theorem selected_owner_unique {anchor : Bool} {n : ℕ} {B : ℕ → Prop}
    (hG : Greedy anchor n B) {b c p : ℕ}
    (hb : B b) (hc : B c) (hp : p.Prime)
    (hpb : p ∣ n-b) (hpc : p ∣ n-c) : b = c := by
  rcases lt_trichotomy b c with hbc | he | hcb
  · have cop : Nat.Coprime (n-c) (n-b) :=
      ((hG c).mp hc).2.2 b hbc (Or.inl hb)
    exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,hpc,hpb⟩) cop)
  · exact he
  · have cop : Nat.Coprime (n-b) (n-c) :=
      ((hG b).mp hb).2.2 c hcb (Or.inl hc)
    exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,hpb,hpc⟩) cop)

/-- The *global* rejected quarter-rough offsets in one interval inject into
the primes of its quarter-to-half band. Multiple witnesses on a single
owner do not invalidate this charge: the prime, not the owner, is the key.
Every rejected mark is counted once. -/
theorem global_owner_prime_capacity {anchor : Bool} {n L U : ℕ}
    {B : ℕ → Prop} (hG : Greedy anchor n B) (A : Finset ℕ)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧
      ∃ bp : ℕ × ℕ, B bp.1 ∧ OwnerTarget n bp.1 bp.2 ∧
        a = bp.1 + 2*bp.2 ∧ 2*bp.1 < a) :
    A.card ≤ ((Finset.range (U+1)).filter
      (fun p => p.Prime ∧ L < 4*p ∧ 2*p ≤ U)).card := by
  classical
  let chosen (a : ℕ) : ℕ × ℕ :=
    if ha : a ∈ A then Classical.choose (hA a ha).2.2 else (0,0)
  have hchosen (a : ℕ) (ha : a ∈ A) :
      B (chosen a).1 ∧ OwnerTarget n (chosen a).1 (chosen a).2 ∧
      a = (chosen a).1 + 2*(chosen a).2 ∧
      2*(chosen a).1 < a := by
    simpa [chosen, ha] using
      (Classical.choose_spec (hA a ha).2.2)
  refine Finset.card_le_card_of_injOn (fun a => (chosen a).2) ?_ ?_
  · intro a ha
    have ⟨hL,hU,_⟩ := hA a ha
    obtain ⟨_,howner,heq,hhalf⟩ := hchosen a ha
    change (chosen a).2 ∈ (Finset.range (U+1)).filter
      (fun p => p.Prime ∧ L < 4*p ∧ 2*p ≤ U)
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, howner.1, by omega, by omega⟩
  · intro a ha c hc hpq
    change (chosen a).2 = (chosen c).2 at hpq
    obtain ⟨hba,howa,heqa,_⟩ := hchosen a ha
    obtain ⟨hbc,howc,heqc,_⟩ := hchosen c hc
    have hpc : (chosen a).2 ∣ n-(chosen c).1 := by
      rw [hpq]
      exact howc.2.2.2.1
    have he : (chosen a).1 = (chosen c).1 :=
      selected_owner_unique hG hba hbc howa.1 howa.2.2.2.1 hpc
    omega

/-- A reciprocal charge for every rejected quarter-rough mark in one
interval, with no "one rejection per owner" assumption. The price is the
actual prime-band capacity divided by the same interval's lower endpoint. -/
theorem global_owner_reciprocal_charge_le {anchor : Bool} {n L U : ℕ}
    {B : ℕ → Prop} (hG : Greedy anchor n B) (A : Finset ℕ)
    (hL : 0 < L)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧
      ∃ bp : ℕ × ℕ, B bp.1 ∧ OwnerTarget n bp.1 bp.2 ∧
        a = bp.1 + 2*bp.2 ∧ 2*bp.1 < a) :
    (∑ a ∈ A, (1 : ℚ) / a) ≤
      (((Finset.range (U+1)).filter
        (fun p => p.Prime ∧ L < 4*p ∧ 2*p ≤ U)).card : ℚ) / L := by
  calc
    _ ≤ ∑ _a ∈ A, (1 : ℚ) / L := by
      apply Finset.sum_le_sum
      intro a ha
      apply one_div_le_one_div_of_le
      · exact_mod_cast hL
      · exact_mod_cast (hA a ha).1
    _ = (A.card : ℚ) / L := by simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right
      · exact_mod_cast global_owner_prime_capacity hG A hA
      · exact_mod_cast (Nat.zero_le L)

/-- Exact pointwise supply test. All weights and bounds refer to one n.
This gives a forced selected candidate IF the finite prime-band budget
is beaten; no unproved supply estimate is smuggled into the theorem. -/
theorem primorial_quarter_supply_if_excess {n Y L U : ℕ}
    {B : ℕ → Prop} (hG : Greedy true n B) (he : n % 2 = 0)
    (hcap : ∀ p, p.Prime → p ∣ n → p ≤ Y)
    (A : Finset ℕ)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧ 8 ≤ a ∧ a < n ∧
      Quarter n a ∧ 3*Y < a)
    (hexcess : ((Finset.range (U+1)).filter
      (fun p => p.Prime ∧ L < 4*p ∧ 2*p ≤ U)).card < A.card) :
    ∃ a ∈ A, B a := by
  by_contra hno
  have hcharged : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧
      ∃ bp : ℕ × ℕ, B bp.1 ∧ OwnerTarget n bp.1 bp.2 ∧
        a = bp.1 + 2*bp.2 ∧ 2*bp.1 < a := by
    intro a ha
    obtain ⟨hL,hU,h8,han,hquarter,hY⟩ := hA a ha
    have hnot : ¬ B a := by intro hb; exact hno ⟨a,ha,hb⟩
    obtain ⟨b,p,hb,ho,haeq,hhalf⟩ :=
      (primorial_owner_transfer hG he h8 han hquarter hcap hY).mp hnot
    exact ⟨hL,hU,⟨(b,p),hb,ho,haeq,hhalf⟩⟩
  have hc := global_owner_prime_capacity hG A hcharged
  omega

#print axioms selected_owner_unique
#print axioms global_owner_prime_capacity
#print axioms global_owner_reciprocal_charge_le
#print axioms primorial_quarter_supply_if_excess
end Erdos460.HalfRough
