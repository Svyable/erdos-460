/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
import ProblemSpec

/-! A disjoint decomposition of the whole reciprocal sum by ordered
prime products. No restriction on multiplicities, scales, or endpoint. -/
open Finset
namespace Erdos460.Quotient
open ProblemSpec
noncomputable section
open scoped Classical

/-- Prime factors of d precede those of u. Equality is allowed. -/
def Ordered (d u : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ d → ∀ q : ℕ, q.Prime → q ∣ u → p ≤ q

/-- A cofactor at a strictly smaller endpoint when d ≥ 2. -/
def fiber (n d : ℕ) := (roughSet (n/d)).filter (Ordered d)

private theorem one_ordered (u : ℕ) : Ordered 1 u := by
  intro p hp hd
  exact False.elim (hp.ne_one (Nat.eq_one_of_dvd_one hd))

private theorem limits {n d u : ℕ} (hu : u ∈ fiber n d) :
    0 < d ∧ 0 < u ∧ d*u+d ≤ n := by
  have hi := mem_Ico.mp (mem_filter.mp (mem_filter.mp hu).1).1
  have hd : d ≠ 0 := by
    intro he
    rw [he,Nat.div_zero] at hi
    omega
  have h := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp
    (show u+1 ≤ n/d from hi.2)
  exact ⟨by omega,hi.1,by nlinarith⟩

private theorem first {n d u : ℕ} (hu : u ∈ fiber n d) (hd : d ≠ 1) :
    (d*u).minFac ∣ d ∧ ¬ Rough (d*u) (n-d*u) := by
  obtain ⟨dp,up,bound⟩ := limits hu
  have dm : d ≤ d*u := by nlinarith
  have ne : d*u ≠ 1 := by omega
  have prime := Nat.minFac_prime ne
  have dv := Nat.minFac_dvd (d*u)
  have small := Nat.minFac_le_of_dvd (show 2 ≤ d by omega) (dvd_mul_right d u)
  refine ⟨?_,?_⟩
  · rcases prime.dvd_mul.mp dv with h | h
    · exact h
    have pd := Nat.minFac_prime hd
    have le := (mem_filter.mp hu).2 _ pd (Nat.minFac_dvd d) _ prime h
    have rev := Nat.minFac_le_of_dvd pd.two_le
      ((Nat.minFac_dvd d).trans (dvd_mul_right d u))
    rw [le_antisymm rev le]
    exact Nat.minFac_dvd d
  · rintro (e | h)
    · exact ne e
    · have := h _ prime dv
      omega

private theorem descend {n d u q : ℕ} (hu : u ∈ fiber n d) (hq : q ∣ d) :
    u ∈ fiber (n/q) (d/q) := by
  obtain ⟨mem,ord⟩ := mem_filter.mp hu
  apply mem_filter.mpr
  constructor
  · rwa [Nat.div_div_eq_div_mul,Nat.mul_div_cancel' hq]
  · intro p hp hd
    exact ord p hp (hd.trans (show d/q ∣ d from ⟨q,(Nat.mul_div_cancel' hq).symm.trans (mul_comm _ _)⟩))

/-- There is exactly one ordered factorization m = d*u in which u
is rough at floor(n/d). It includes the terminal cofactor 1. -/
theorem unique_split (n m : ℕ) (hm : m ∈ Ico 1 n) :
    ∃! d : ℕ, ∃ u ∈ fiber n d, d*u = m := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    obtain ⟨pos,lt⟩ := mem_Ico.mp hm
    by_cases rough : Rough m (n-m)
    · refine ⟨1, ⟨m,?_,one_mul m⟩, ?_⟩
      · unfold fiber
        rw [Nat.div_one]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,rough⟩,one_ordered m⟩
      · rintro d ⟨u,hu,eq⟩
        by_contra h
        exact (first hu h).2 (by rw [eq]; exact rough)
    have ne : m ≠ 1 := fun e => rough (Or.inl e)
    let q := m.minFac
    have pq : q.Prime := Nat.minFac_prime ne
    have qm : q ∣ m := Nat.minFac_dvd _
    have qa : q ≤ n-m := by
      by_contra! bad
      exact rough (Or.inr fun p hp hd =>
        bad.trans_le (Nat.minFac_le_of_dvd hp.two_le hd))
    have qp := pq.pos
    have small := Nat.div_lt_self (show 0 < n by omega) pq.one_lt
    have back : q*(m/q) = m := Nat.mul_div_cancel' qm
    have sub : m/q ∈ Ico 1 (n/q) := by
      apply mem_Ico.mpr
      constructor
      · exact (Nat.le_div_iff_mul_le qp).mpr (by simpa using Nat.le_of_dvd pos qm)
      · apply (Nat.le_div_iff_mul_le qp).mpr
        nlinarith
    obtain ⟨e,⟨v,hv,eq⟩,uniq⟩ := ih (n/q) small (m/q) sub
    have recov : q*(e*v) = m := by rw [eq,back]
    refine ⟨q*e,⟨v,?_,by rw [mul_assoc,recov]⟩,?_⟩
    · obtain ⟨mem,ord⟩ := mem_filter.mp hv
      apply mem_filter.mpr
      constructor
      · rwa [Nat.div_div_eq_div_mul] at mem
      · intro p hp hd r hr dr
        rcases hp.dvd_mul.mp hd with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hp pq).mp h]
          have rm : r ∣ m := by
            rw [← recov]
            exact (dr.trans (dvd_mul_left v e)).trans (dvd_mul_left (e*v) q)
          exact Nat.minFac_le_of_dvd hr.two_le rm
        · exact ord p hp h r hr dr
    · rintro d ⟨u,hu,hdu⟩
      have nd : d ≠ 1 := by
        intro he
        subst d
        rw [one_mul] at hdu
        subst u
        have mem := (mem_filter.mp hu).1
        rw [Nat.div_one] at mem
        exact rough (mem_filter.mp mem).2
      have qd : q ∣ d := by
        have h := (first hu nd).1
        rw [hdu] at h
        exact h
      have ed : d/q = e := by
        apply uniq
        refine ⟨u,descend hu qd,?_⟩
        apply Nat.eq_of_mul_eq_mul_left qp
        rw [← mul_assoc,Nat.mul_div_cancel' qd,back,hdu]
      rw [← ed,Nat.mul_div_cancel' qd]

/-- The partition transports any weight, including a restricted window. -/
theorem disintegrate (n : ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ Icc 1 n, ∑ u ∈ fiber n d, w (d*u)) = ∑ m ∈ Ico 1 n, w m := by
  rw [sum_sigma' (σ := fun _ : ℕ => ℕ)]
  refine sum_bij (fun t _ => t.1*t.2) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨a,b,c⟩ := limits (mem_sigma.mp ht).2
    exact mem_Ico.mpr ⟨Nat.mul_pos a b,by omega⟩
  · rintro ⟨d,u⟩ ht ⟨e,v⟩ hs he
    change d*u = e*v at he
    have hu : u ∈ fiber n d := (mem_sigma.mp ht).2
    have hv : v ∈ fiber n e := (mem_sigma.mp hs).2
    obtain ⟨a,b,c⟩ := limits hu
    have mem : d*u ∈ Ico 1 n := mem_Ico.mpr ⟨Nat.mul_pos a b,by omega⟩
    have eq : d = e := (unique_split n (d*u) mem).unique ⟨u,hu,rfl⟩ ⟨v,hv,he.symm⟩
    subst e
    have uv := Nat.eq_of_mul_eq_mul_left a he
    subst v
    rfl
  · intro m hm
    obtain ⟨d,⟨u,hu,e⟩,_⟩ := unique_split n m hm
    obtain ⟨a,_,c⟩ := limits hu
    exact ⟨⟨d,u⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨a,by omega⟩,hu⟩,e⟩
  · intros
    rfl

def total (n : ℕ) : ℝ := weight n (Ico 1 n)

def exactCost (n d u : ℕ) : ℝ := 1 / ((n-d*u : ℕ) : ℝ)

def debit (n : ℕ) : ℝ := ∑ d ∈ Icc 2 n, ∑ u ∈ fiber n d, exactCost n d u

/-- The term d=1 is precisely the genuine forced rough sum. -/
theorem balance {n : ℕ} (hn : 1 ≤ n) :
    forcedWeight n + debit n = total n := by
  have h := disintegrate n (fun m => 1 / ((n-m : ℕ) : ℝ))
  have eq : Icc 1 n = insert 1 (Icc 2 n) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  have root : fiber n 1 = roughSet n := by
    ext u
    simp [fiber,one_ordered]
  rw [eq,sum_insert (by simp),root] at h
  simpa only [one_mul,forcedWeight,debit,total,weight,exactCost] using h

/-- No source injectivity is assumed. At any fixed d all of its
contributions fit inside a single smaller rough sum. -/
theorem fiber_cap (n d : ℕ) :
    (∑ u ∈ fiber n d, exactCost n d u) ≤ (1/(d : ℝ)) * forcedWeight (n/d) := by
  unfold forcedWeight weight
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show fiber n d ⊆ roughSet (n/d) from filter_subset _ _) (by intros; positivity))
  apply sum_le_sum
  intro u hu
  obtain ⟨dp,_,bound⟩ := limits hu
  have lt := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hu).1).1).2
  have le : d * (n/d-u) ≤ n-d*u := by
    rw [Nat.mul_sub]
    exact Nat.sub_le_sub_right (Nat.mul_div_le n d) _
  have pos := Nat.mul_pos dp (Nat.sub_pos_of_lt lt)
  unfold exactCost
  rw [div_mul_div_comm, one_mul, ← Nat.cast_mul]
  exact one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast le)

end
end Erdos460.Quotient
#print axioms Erdos460.Quotient.unique_split
#print axioms Erdos460.Quotient.disintegrate
#print axioms Erdos460.Quotient.balance
#print axioms Erdos460.Quotient.fiber_cap
