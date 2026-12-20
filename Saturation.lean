module
public import CofactorSieve
public import Oscillation
public import Mathlib.NumberTheory.Bertrand

@[expose] public section
namespace Erdos460.Saturation
open Finset ResidueBands CofactorSieve ProblemSpec

def Frozen (n M : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ M → p ∣ n

theorem empty_band {n L M : ℕ} (h : Frozen n M)
    (hl : 2 ≤ L) (hu : 2*L ≤ M) : free n L = ∅ := by
  classical
  rw [exact_band n L hl]
  apply eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨hr,h1,h2⟩ := mem_filter.mp hm
  have r : Rough m (n-m) := (mem_filter.mp hr).2
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n-m ≠ 1 by omega)
  have le := Nat.le_of_dvd (show 0 < n-m by omega) hd
  have hm' := Nat.dvd_sub (h p hp (by omega)) hd
  rw [Nat.sub_sub_self (by omega : m ≤ n)] at hm'
  have ne : m ≠ 1 := fun e => hp.not_dvd_one (e ▸ hm')
  exact (r.resolve_left ne p hp hm').not_ge le

/-- No vacuous saturation: every band has a candidate, and every
subfamily has exactly as many distinct prime witnesses as members. -/
theorem perfect {n L M : ℕ} (hn : M < n) (h : Frozen n M)
    (hl : 2 ≤ L) (hu : 2*L ≤ M) :
    (candidates n L).Nonempty ∧
    ∀ S ⊆ candidates n L, (neighbors n L S).card = S.card := by
  constructor
  · obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul L (by omega)
    refine ⟨n-p,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by omega,by omega,?_⟩⟩
    intro q hq hprime eq
    rw [Nat.sub_sub_self (by omega : p ≤ n), Nat.mod_eq_zero_of_dvd
      (h q hprime (by omega))] at eq
    have := (Nat.prime_dvd_prime_iff_eq hprime hp).mp (Nat.dvd_of_mod_eq_zero eq)
    omega
  intro S hs
  have key : ∀ p ∈ neighbors n L S, n-p ∈ S ∧ p < n := by
    intro p hp
    obtain ⟨hg,hm⟩ := mem_filter.mp hp
    obtain ⟨hi,pr,hq,_⟩ := mem_filter.mp hg
    have le := (mem_Ioc.mp hi).2
    rw [Nat.mul_sub, mul_one, Nat.mul_div_cancel' (h p pr (by omega))] at hm
    exact ⟨hm,by omega⟩
  apply le_antisymm
  · apply card_le_card_of_injOn (fun p => n-p)
    · exact fun p hp => (key p hp).1
    · intro p hp q hq eq
      have := (key p hp).2
      have := (key q hq).2
      change n-p = n-q at eq
      omega
  · have b := local_expansion n L hl hs
    rw [empty_band h hl hu, card_empty] at b
    omega

/-- The opposite behavior can be forced later on the very same input.
The whole construction persists along an infinite progression. -/
theorem progression (M : ℕ) (C : ℝ) :
    ∃ D t : ℕ, 0 < D ∧ 0 < t ∧
      ∀ Q > t + M, D ∣ Q →
        (∀ L, 2 ≤ L → 2*L ≤ M →
          (candidates (Q-t) L).Nonempty ∧ free (Q-t) L = ∅ ∧
          ∀ S ⊆ candidates (Q-t) L, (neighbors (Q-t) L S).card = S.card) ∧
        C < weight (Q-t) ((roughSet (Q-t)).filter fun m => M < Q-t-m) := by
  classical
  let t := M.factorial
  have ht : 0 < t := Nat.factorial_pos _
  let B := (Icc 3 (t+M)).filter Nat.Prime
  obtain ⟨y,hy⟩ := oddPrimeSum_unbounded (C + ∑ p ∈ B, 1/(p:ℝ))
  let P := ((Icc 3 y).filter Nat.Prime) \ B
  have big : C < ∑ p ∈ P, 1/(p:ℝ) := by
    have sub : (Icc 3 y).filter Nat.Prime ⊆ P ∪ B := by
      intro p hp
      by_cases h : p ∈ B
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
    have e := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ)) sub
      (by intros; positivity)
    rw [sum_union (show Disjoint P B from sdiff_disjoint)] at e
    linarith
  have info : ∀ p ∈ P, p.Prime ∧ t+M < p ∧ p ≤ y := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    obtain ⟨hi,pr⟩ := mem_filter.mp ha
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    exact ⟨pr,lt_of_not_ge (fun h => hb (mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,h⟩,pr⟩)),up⟩
  let D := (y+M+1).factorial
  refine ⟨D,t,Nat.factorial_pos _,ht,?_⟩
  intro Q hQ hd
  have dv : ∀ d : ℕ, 0 < d → d ≤ y+M+1 → d ∣ Q :=
    fun d h1 h2 => dvd_trans (Nat.dvd_factorial h1 h2) hd
  have hyQ := Nat.le_of_dvd (show 0 < Q by omega) (dv (y+M+1) (by omega) le_rfl)
  have fr : Frozen (Q-t) M := by
    intro p hp hle
    exact Nat.dvd_sub (dv p hp.pos (by omega)) (Nat.dvd_factorial hp.pos hle)
  constructor
  · intro L hl hu
    have hn : M < Q-t := by omega
    have pf := perfect hn fr hl hu
    exact ⟨pf.1,empty_band fr hl hu,pf.2⟩
  have sub : P.image (fun p => Q-p) ⊆
      (roughSet (Q-t)).filter fun m => M < Q-t-m := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨pr,hlo,hup⟩ := info p hp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩,by omega⟩
    right
    intro q hq hdiv
    by_contra! hsmall
    have hqp := Nat.dvd_sub (dv q hq.pos (by omega)) hdiv
    rw [Nat.sub_sub_self (by omega : p ≤ Q)] at hqp
    have := (Nat.prime_dvd_prime_iff_eq hq pr).mp hqp
    omega
  have inj : Set.InjOn (fun p => Q-p) (P : Set ℕ) := by
    intro p hp q hq e
    have := (info p hp).2.2
    have := (info q hq).2.2
    change Q-p = Q-q at e
    omega
  refine big.trans_le (le_trans (b := weight (Q-t) (P.image fun p => Q-p)) ?_ ?_)
  · unfold weight
    rw [sum_image inj]
    apply sum_le_sum
    intro p hp
    obtain ⟨_,hlo,hup⟩ := info p hp
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0 < Q-t-(Q-p) by omega)
    · exact_mod_cast (show Q-t-(Q-p) ≤ p by omega)
  · exact sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)

/-- The first missing odd prime still escapes after a one-step shift.
Its new offset p+1 is even and greater than two, hence not prime. -/
theorem prefix_cost (n K : ℕ) (hk : 2 ≤ K) (hn : 2*K < n)
    (quiet : ∀ L, 2 ≤ L → L ≤ K → free n L = ∅) :
    primorial (2*K) ∣ n - n%2 := by
  classical
  let x := n - n%2
  have hx : 2 ∣ x := by unfold x; omega
  have hnx : x ≤ n ∧ n ≤ x+1 := by unfold x; omega
  have cost : Frozen x (2*K) := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro hp hle
      by_cases e : p = 2
      · exact e.symm ▸ hx
      have hp2 := hp.two_le
      have po : ¬ 2 ∣ p := fun d => e ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d).symm
      by_contra miss
      let L := min K (p-1)
      have hl : 2 ≤ L := by unfold L; omega
      have hb := quiet L hl (min_le_left _ _)
      rw [exact_band n L hl] at hb
      have r : Rough (x-p) (n-(x-p)) := by
        right
        intro q hq hd
        by_contra! hsmall
        have le : q ≤ p := by
          by_contra! hg
          have d : 2 ∣ q := by omega
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp d
          omega
        have qx : q ∣ x := by
          by_cases eq : q = p
          · subst q
            simpa [Nat.sub_add_cancel (by omega : p ≤ x)] using Nat.dvd_add hd (dvd_refl p)
          exact ih q (by omega) hq (by omega)
        have qp := Nat.dvd_sub qx hd
        rw [Nat.sub_sub_self (by omega : p ≤ x)] at qp
        exact miss (((Nat.prime_dvd_prime_iff_eq hq hp).mp qp) ▸ qx)
      have hm : x-p ∈ roughSet n :=
        mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,r⟩
      exact (eq_empty_iff_forall_notMem.mp hb) _ (mem_filter.mpr ⟨hm,by unfold L; omega⟩)
  unfold primorial
  refine prod_primes_dvd _ ?_ ?_
  · intro p hp
    exact (mem_filter.mp hp).2.prime
  intro p hp
  exact cost p (mem_filter.mp hp).2 (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1))

/-- Below the primorial threshold some subfamily has a genuine deficit. -/
theorem escape (n K : ℕ) (hk : 2 ≤ K) (hn : 2*K < n)
    (small : n < primorial (2*K)) :
    ∃ L, 2 ≤ L ∧ L ≤ K ∧ ∃ S ⊆ candidates n L, (neighbors n L S).card < S.card := by
  by_contra! h
  have quiet : ∀ L, 2 ≤ L → L ≤ K → free n L = ∅ := by
    intro L hl hu
    have he := h L hl hu (free n L) sdiff_subset
    rw [free_neighbors n L hl, card_empty] at he
    exact card_eq_zero.mp (by omega)
  have := Nat.le_of_dvd (show 0 < n - n%2 by omega) (prefix_cost n K hk hn quiet)
  omega

/-- Exact classification with the endpoint rounded down to even. -/
theorem prefix_iff (n K : ℕ) (hk : 2 ≤ K) (hn : 2*K < n) :
    (∀ L, 2 ≤ L → L ≤ K → free n L = ∅) ↔ primorial (2*K) ∣ n - n%2 := by
  classical
  refine ⟨prefix_cost n K hk hn, ?_⟩
  intro hd L hl hu
  rw [exact_band n L hl]
  apply eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨hr,h1,h2⟩ := mem_filter.mp hm
  have r : Rough m (n-m) := (mem_filter.mp hr).2
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show n-n%2-m ≠ 1 by omega)
  have le := Nat.le_of_dvd (show 0 < n-n%2-m by omega) dp
  have dx : p ∣ n-n%2 := dvd_trans ((Nat.Prime.dvd_primorial_iff hp).mpr (by omega)) hd
  have dm := Nat.dvd_sub dx dp
  rw [Nat.sub_sub_self (by omega : m ≤ n-n%2)] at dm
  have ne : m ≠ 1 := fun e => hp.not_dvd_one (e ▸ dm)
  have := r.resolve_left ne p hp dm
  omega

/-- Testing only powers of two gives the same obstruction. -/
theorem dyadic_iff (n k : ℕ) (hn : 2 * 2^(k+1) < n) :
    (∀ j ≤ k, free n (2^(j+1)) = ∅) ↔
      primorial (2 * 2^(k+1)) ∣ n - n%2 := by
  classical
  have hpow (j : ℕ) : 2 ≤ (2:ℕ)^(j+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^j := by positivity
    omega
  rw [← prefix_iff n _ (hpow k) hn]
  constructor
  · intro quiet L hl hu
    rw [exact_band n L hl]
    apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    obtain ⟨hr,h1,h2⟩ := mem_filter.mp hm
    let j := Nat.find (show ∃ i : ℕ, n-m ≤ 2 * 2^(i+1) from ⟨k,by omega⟩)
    have ex : ∃ i : ℕ, n-m ≤ 2 * 2^(i+1) := ⟨k,by omega⟩
    have hj : j ≤ k := Nat.find_min' ex (by omega)
    have up : n-m ≤ 2 * 2^(j+1) := Nat.find_spec ex
    have lo : 2^(j+1) < n-m := by
      by_cases h : j = 0
      · rw [h]; norm_num; omega
      have e := Nat.find_min ex (show j-1 < j by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at e
      rw [pow_succ']
      exact lt_of_not_ge e
    have q := quiet j hj
    rw [exact_band n _ (hpow j)] at q
    exact (eq_empty_iff_forall_notMem.mp q) _ (mem_filter.mpr ⟨hr,lo,up⟩)
  · intro h j hj
    exact h _ (hpow j) (Nat.pow_le_pow_right (by decide) (by omega))

end Erdos460.Saturation
#print axioms Erdos460.Saturation.empty_band
#print axioms Erdos460.Saturation.prefix_iff
#print axioms Erdos460.Saturation.perfect
#print axioms Erdos460.Saturation.progression
#print axioms Erdos460.Saturation.prefix_cost
#print axioms Erdos460.Saturation.escape
#print axioms Erdos460.Saturation.dyadic_iff
