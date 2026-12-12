import WeightedDivisorBudget

/-! Finite rational-resonance height bound. This is the integer core of
the dyadic reciprocal estimate; no logarithmic/asymptotic theorem is claimed.
Reuses the existing squarefree prime-product divisibility equivalence. -/
open scoped BigOperators
namespace Erdos460.Resonance

open Erdos460.WeightedDivisorBudget

private theorem dvd_product_of_witness {ι : Type*} (W : Finset ι)
    (f : ι → ℕ) {p : ℕ} (h : ∃ w ∈ W, p ∣ f w) :
    p ∣ ∏ w ∈ W, f w := by
  classical
  induction W using Finset.induction_on with
  | empty => simp at h
  | @insert w W hw ih =>
    rw [Finset.prod_insert hw]
    obtain ⟨t,ht,hd⟩ := h
    rcases Finset.mem_insert.mp ht with he | ht
    · subst t
      exact dvd_trans hd (dvd_mul_right _ _)
    · exact dvd_trans (ih ⟨t,ht,hd⟩) (dvd_mul_left _ _)

/-- Distinct primes with witnesses in a finite list of positive integers
cannot have product exceeding the product of those integers. The same
witness may serve arbitrarily many primes; no independence is needed. -/
theorem witness_height {ι : Type*} (S : Finset ℕ) (W : Finset ι)
    (f : ι → ℕ) (P H : ℕ)
    (hp : ∀ p ∈ S, p.Prime)
    (hlo : ∀ p ∈ S, P ≤ p)
    (hf : ∀ w ∈ W, 0 < f w ∧ f w ≤ H)
    (hw : ∀ p ∈ S, ∃ w ∈ W, p ∣ f w) :
    P ^ S.card ≤ H ^ W.card := by
  have hd : (∏ p ∈ S, p) ∣ ∏ w ∈ W, f w :=
    (prime_prod_dvd_iff S (∏ w ∈ W, f w) hp).mpr
      (fun p hpS => dvd_product_of_witness W f (hw p hpS))
  have hpos : 0 < ∏ w ∈ W, f w := by
    classical
    exact Finset.prod_pos (fun w hw' => (hf w hw').1)
  calc
    P ^ S.card = ∏ _p ∈ S, P := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod hlo
    _ ≤ ∏ w ∈ W, f w := Nat.le_of_dvd hpos hd
    _ ≤ ∏ _w ∈ W, H := Finset.prod_le_prod (fun w hw' => (hf w hw').2)
    _ = H ^ W.card := by rw [Finset.prod_const]

/-- A signed residual bounded by R, for a multiplier between 1 and V.
The two witnesses are represented in naturals to avoid truncation:
the height theorem separately requires R < n. -/
def Resonant (n V R p : ℕ) : Prop :=
  ∃ v : ℕ, v < V ∧ ∃ s : ℕ, s ≤ R ∧
    (p ∣ (v+1)*n+s ∨ p ∣ (v+1)*n-s)

/-- Exact integer dyadic-bin height estimate. Taking logarithms when P>1
gives |S| log P <= 2 V (R+1) log(V*n+R). This is the finite
concentration obstruction for rational resonances. -/
theorem resonance_height (n V R P : ℕ) (S : Finset ℕ)
    (hr : R < n) (hp : ∀ p ∈ S, p.Prime)
    (hlo : ∀ p ∈ S, P ≤ p)
    (hres : ∀ p ∈ S, Resonant n V R p) :
    P ^ S.card ≤ ((V*n+R)^2) ^ (V*(R+1)) := by
  let W := (Finset.range V).product (Finset.range (R+1))
  let f : ℕ × ℕ → ℕ := fun w =>
    ((w.1+1)*n+w.2)*((w.1+1)*n-w.2)
  have hc : W.card = V*(R+1) := by simp [W]
  rw [← hc]
  apply witness_height S W f P ((V*n+R)^2) hp hlo
  · intro w hw
    have hmem := Finset.mem_product.mp hw
    have hv : w.1 < V := Finset.mem_range.mp hmem.1
    have hs : w.2 ≤ R := by have := Finset.mem_range.mp hmem.2; omega
    have hmin : n ≤ (w.1+1)*n := by
      simpa using Nat.mul_le_mul_right n (show 1 ≤ w.1+1 by omega)
    have hmax : (w.1+1)*n ≤ V*n :=
      Nat.mul_le_mul_right n (by omega)
    dsimp [f]
    constructor
    · exact Nat.mul_pos (by omega) (by omega)
    · rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
  · intro p hps
    obtain ⟨v,hv,s,hs,hdiv⟩ := hres p hps
    refine ⟨(v,s), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hv,Finset.mem_range.mpr (by omega)⟩, ?_⟩
    dsimp [f]
    rcases hdiv with hd | hd
    · exact dvd_trans hd (dvd_mul_right _ _)
    · exact dvd_trans hd (dvd_mul_left _ _)

end Erdos460.Resonance

#print axioms Erdos460.Resonance.witness_height
#print axioms Erdos460.Resonance.resonance_height
