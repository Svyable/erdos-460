module
public import Finite

@[expose] public section

/-!
# Pointwise selected-pair dilation obstruction

The finite greedy selection is not a stationary correlation process. For
an endpoint congruent to 1 modulo a factorial, the pair at offsets (1,2)
is selected, but every pair (1,1+p) with a prime p in the factorial is
rejected. Hence its prime-reciprocal-weighted squared discrepancy cannot
have an endpoint-uniform bound. This does not refute the averaged
conditional entropy mechanism, nor answer Erdős 460(i) or (iii).
-/

open scoped BigOperators
namespace Erdos460.GreedyDilationGap

/-- A forced rough positive offset is selected in either convention. -/
private theorem selected_of_rough {n a : ℕ} {A : Finset ℕ} {b : Bool}
    (hG : Greedy b n A) (ha : 0 < a) (han : a < n)
    (hr : Rough (n-a) a) : n-a ∈ A := by
  classical
  apply rough_forced hG
  unfold roughSet
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), ?_⟩
  rw [show n-(n-a) = a by omega]
  exact hr

/-- The first two offsets survive, and every prime dilation of their
gap with prime at most D is blocked by offset one on the same endpoint. -/
theorem factorial_pair_gap {n D : ℕ} {b : Bool} {A : Finset ℕ}
    (hD : 2 ≤ D) (hn : D+1 < n) (hfac : D.factorial ∣ n-1)
    (hG : Greedy b n A) :
    n-1 ∈ A ∧ n-2 ∈ A ∧
      ∀ p : ℕ, p.Prime → p ≤ D → n-(1+p) ∉ A := by
  have h1 : n-1 ∈ A := selected_of_rough (a := 1) hG (by omega) (by omega)
    (Or.inr fun _ hp _ ↦ hp.two_le)
  have htwo : 2 ∣ n-1 := (Nat.dvd_factorial (by decide : 0 < 2) hD).trans hfac
  have h2 : n-2 ∈ A := by
    apply selected_of_rough (a := 2) hG (by omega) (by omega)
    right
    intro q hq hqd
    by_contra! hle
    have hqe : q = 2 := by have := hq.two_le; omega
    subst q
    have hd := Nat.dvd_sub htwo hqd
    rw [show n-1-(n-2) = 1 by omega] at hd
    exact (by decide : ¬ 2 ∣ 1) hd
  refine ⟨h1, h2, fun p hp hpD hm ↦ ?_⟩
  have hpn := (Nat.dvd_factorial hp.pos hpD).trans hfac
  have hpd : p ∣ n-(1+p) := by
    have hd := Nat.dvd_sub hpn (dvd_refl p)
    rwa [show n-1-p = n-(1+p) by omega] at hd
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpd, hpn⟩)
    (hG.1.2 hm h1 (by have := hp.two_le; omega))

/-- Indicator of actual greedy selection in offset coordinates. -/
noncomputable def selectedValue (n : ℕ) (A : Finset ℕ) (a : ℕ) : ℝ :=
  if n-a ∈ A then 1 else 0

/-- Prime-reciprocal sum of squared pointwise pair discrepancies from
(1,2) to (1,1+p); not an averaged stationary correlation. -/
noncomputable def pairCharge (n : ℕ) (A : Finset ℕ) (P : Finset Nat.Primes) : ℝ :=
  ∑ p ∈ P, (1 / p : ℝ) *
    (selectedValue n A 1 * selectedValue n A 2 -
      selectedValue n A 1 * selectedValue n A (1+(p : ℕ)))^2

/-- The discrepancy achieves the entire prime harmonic tariff. -/
theorem exact_pair_charge {n D : ℕ} {b : Bool} {A : Finset ℕ}
    (hD : 2 ≤ D) (hn : D+1 < n) (hfac : D.factorial ∣ n-1)
    (hG : Greedy b n A) (P : Finset Nat.Primes)
    (hP : ∀ p ∈ P, (p : ℕ) ≤ D) :
    pairCharge n A P = ∑ p ∈ P, (1 / p : ℝ) := by
  obtain ⟨h1,h2,hp⟩ := factorial_pair_gap hD hn hfac hG
  unfold pairCharge
  apply Finset.sum_congr rfl
  intro p hpP
  have hblock := hp (p : ℕ) p.property (hP p hpP)
  simp [selectedValue, h1, h2, hblock]

/-- There is no endpoint-uniform entropy-style budget for this
pointwise dilation charge. Both greedy conventions have the same
witness endpoint; prime harmonic divergence supplies arbitrary C. -/
theorem unbounded_pointwise_charge (C : ℝ) (K : ℕ) :
    ∃ n : ℕ, ∃ P : Finset Nat.Primes, K ≤ n ∧
      (∀ p ∈ P, 1 + (p : ℕ) < n) ∧
      ∀ b : Bool, ∀ A : Finset ℕ, Greedy b n A → C < pairCharge n A P := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Finset Nat.Primes, C < ∑ p ∈ P, (1 / p : ℝ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div
      (summable_of_sum_le (fun _ ↦ by positivity) h)
  let D := P.sup (fun p : Nat.Primes ↦ (p : ℕ)) + 2
  have hD : 2 ≤ D := by dsimp [D]; omega
  have hle (p : Nat.Primes) (hp : p ∈ P) : (p : ℕ) ≤ D := by
    have hs := Finset.le_sup (f := fun q : Nat.Primes ↦ (q : ℕ)) hp
    dsimp [D]
    omega
  let n := 1 + D.factorial * (K + D + 2)
  have hmul : K+D+2 ≤ D.factorial * (K+D+2) := by
    simpa only [one_mul] using
      Nat.mul_le_mul_right (K+D+2) (Nat.succ_le_of_lt (Nat.factorial_pos D))
  have hn : D+1 < n := by dsimp [n]; omega
  have hnK : K ≤ n := by dsimp [n]; omega
  have hfac : D.factorial ∣ n-1 := by
    refine ⟨K+D+2, ?_⟩
    dsimp [n]
    omega
  refine ⟨n,P,hnK,fun p hp ↦ by have := hle p hp; omega,?_⟩
  intro b A hG
  rw [exact_pair_charge hD hn hfac hG P hle]
  exact hP

end Erdos460.GreedyDilationGap

#print axioms Erdos460.GreedyDilationGap.factorial_pair_gap
#print axioms Erdos460.GreedyDilationGap.exact_pair_charge
#print axioms Erdos460.GreedyDilationGap.unbounded_pointwise_charge
