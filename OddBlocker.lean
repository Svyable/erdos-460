module
public import ProblemSpec

@[expose] public section
namespace Erdos460.OddBlocker
open Finset ProblemSpec

/-- First offset at least p with n - offset an odd multiple of p. -/
def slot (n p : ℕ) := p + n % (2 * p)

/-- No search over multiples. Oddness fixes the quotient modulo two.
The strict endpoint 3p is essential. -/
theorem recover {n m p : ℕ} (hm : m < n) (ho : ¬ 2 ∣ m)
    (hd : p ∣ m) (ha : p ≤ n - m) (hu : n - m < 3 * p) :
    n - m = slot n p := by
  obtain ⟨k, hk⟩ := hd
  have hodd : ¬ 2 ∣ k := fun h => ho (hk.symm ▸ dvd_mul_of_dvd_right h p : 2 ∣ m)
  have he : k = 2 * (k / 2) + 1 := by omega
  have he' : m = 2 * p * (k / 2) + p := by
    calc
      m = p * (2 * (k / 2) + 1) := hk.trans (congrArg (p * ·) he)
      _ = _ := by ring
  have hn : n = (n - m - p) + 2 * p * (k / 2 + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hr : n % (2 * p) = n - m - p := by
    conv_lhs => rw [hn, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  unfold slot
  omega

/-- Prime budget with an endpoint-dependent gate. -/
def gates (n L U : ℕ) :=
  (Ioc L U).filter fun p => p.Prime ∧ slot n p ≤ U

theorem locate {n L U m : ℕ} (hL : 2 ≤ L) (hU : U ≤ 3 * L)
    (hm : m ∈ Ico 1 n) (ha : n - m ≤ U) (hr : Rough m L)
    (hb : m ∉ roughSet n) :
    m.minFac ∈ gates n L U ∧ n - m = slot n m.minFac := by
  classical
  have h : ¬ Rough m (n-m) := fun r => hb (mem_filter.mpr ⟨hm, r⟩)
  have hn : m ≠ 1 := fun e => h (.inl e)
  have hp := Nat.minFac_prime hn
  have hd := Nat.minFac_dvd m
  have hl := hr.resolve_left hn
  have hlt := hl _ hp hd
  have hle : m.minFac ≤ n - m := by
    by_contra! hx
    exact h (.inr fun q hq hdq => hx.trans_le (Nat.minFac_le_of_dvd hq.two_le hdq))
  have he := recover (mem_Ico.mp hm).2
    (fun d => (hl 2 Nat.prime_two d).not_ge hL) hd hle (by omega)
  exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlt, by omega⟩, hp, he ▸ ha⟩, he⟩

/-- Each active prime is tested at just one translate. The least-factor
test assigns composites uniquely even when several primes could block. -/
def owners (n L U : ℕ) (S : Finset ℕ) :=
  (gates n L U).filter fun p =>
    n - slot n p ∈ S ∧ (n - slot n p).minFac = p

noncomputable def charge (n : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, 1 / (slot n p : ℝ)

theorem balance (n L U : ℕ) (S : Finset ℕ) (hL : 2 ≤ L) (hU : U ≤ 3 * L)
    (hs : ∀ m ∈ S, m ∈ Ico 1 n ∧ n - m ≤ U ∧ Rough m L) :
    weight n S - charge n (owners n L U S) = weight n (S ∩ roughSet n) := by
  classical
  let B := S \ (S ∩ roughSet n)
  have loc : ∀ m ∈ B, m.minFac ∈ gates n L U ∧ n - m = slot n m.minFac := by
    intro m hm
    obtain ⟨h, h'⟩ := mem_sdiff.mp hm
    obtain ⟨hi, ha, hr⟩ := hs m h
    exact locate hL hU hi ha hr (fun r => h' (mem_inter.mpr ⟨h,r⟩))
  have inv : ∀ m ∈ B, n - slot n m.minFac = m := by
    intro m hm
    have ht := (mem_Ico.mp (hs m (mem_sdiff.mp hm).1).1).2
    rw [← (loc m hm).2]
    omega
  have inj : Set.InjOn Nat.minFac (B : Set ℕ) := by
    intro x hx y hy he
    exact (inv x hx).symm.trans ((congrArg (fun p => n - slot n p) he).trans (inv y hy))
  have img : B.image Nat.minFac = owners n L U S := by
    ext p
    constructor
    · intro hp
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hp
      refine mem_filter.mpr ⟨(loc m hm).1, ?_⟩
      rw [inv m hm]
      exact ⟨(mem_sdiff.mp hm).1, rfl⟩
    · intro hp
      obtain ⟨hg, hm, he⟩ := mem_filter.mp hp
      obtain ⟨_, hprime, _⟩ := mem_filter.mp hg
      refine mem_image.mpr ⟨_, mem_sdiff.mpr ⟨hm, ?_⟩, he⟩
      intro h
      have hr : Rough (n - slot n p) (n - (n - slot n p)) :=
        (mem_filter.mp (mem_inter.mp h).2).2
      have ht := mem_Ico.mp (hs _ hm).1
      have hd : p ∣ n - slot n p := by
        have d := Nat.minFac_dvd (n - slot n p)
        rw [he] at d
        exact d
      have hle := Nat.le_of_dvd ht.1 hd
      have hgt := (hr.resolve_left (by have := hprime.two_le; omega)) p hprime hd
      unfold slot at *
      omega
  have cost : charge n (owners n L U S) = weight n B := by
    unfold charge weight
    rw [← img, sum_image inj]
    exact sum_congr rfl fun m hm => by rw [(loc m hm).2]
  rw [cost, sub_eq_iff_eq_add, add_comm]
  exact (sum_sdiff (show S ∩ roughSet n ⊆ S from inter_subset_left)
    (f := fun m => 1 / ((n - m : ℕ) : ℝ))).symm

/-- The prime gate alone gives a lower bound without testing any owner. -/
theorem lower (n L U : ℕ) (S : Finset ℕ) (hL : 2 ≤ L) (hU : U ≤ 3 * L)
    (hs : ∀ m ∈ S, m ∈ Ico 1 n ∧ n - m ≤ U ∧ Rough m L) :
    weight n S - charge n (gates n L U) ≤ weight n (S ∩ roughSet n) := by
  rw [← balance n L U S hL hU hs]
  apply sub_le_sub_left
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)

/-- Disjoint candidate blocks can use different cutoffs at the same n. -/
theorem aggregate (n : ℕ) (J : Finset ℕ) (S : ℕ → Finset ℕ) (U : ℕ → ℕ)
    (h : ∀ j ∈ J, 2 ≤ j ∧ U j ≤ 3 * j ∧
      ∀ m ∈ S j, m ∈ Ico 1 n ∧ n - m ≤ U j ∧ Rough m j)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j)) :
    (∑ j ∈ J, (weight n (S j) - charge n (gates n j (U j)))) ≤ forcedWeight n := by
  let T := fun j => S j ∩ roughSet n
  have hd' : (J : Set ℕ).PairwiseDisjoint T := by
    intro i hi j hj e
    exact (hd i hi j hj e).mono inter_subset_left inter_subset_left
  have sub : J.biUnion T ⊆ roughSet n := by
    intro m hm
    obtain ⟨i, _, ht⟩ := mem_biUnion.mp hm
    exact (mem_inter.mp ht).2
  refine le_trans (b := ∑ j ∈ J, weight n (T j)) (sum_le_sum ?_) ?_
  · intro j hj
    exact lower n j _ _ (h j hj).1 (h j hj).2.1 (h j hj).2.2
  · unfold forcedWeight weight
    rw [← sum_biUnion hd']
    exact sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)

/-- The remaining supply estimate only mentions fixed-cutoff candidates
and prime residues. The same estimate works for either greedy convention. -/
theorem divergence (b : Bool)
    (supply : ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      ∃ (J : Finset ℕ) (S : ℕ → Finset ℕ) (U : ℕ → ℕ),
        (∀ j ∈ J, 2 ≤ j ∧ U j ≤ 3 * j ∧
          ∀ m ∈ S j, m ∈ Ico 1 n ∧ n - m ≤ U j ∧ Rough m j) ∧
        (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j)) ∧
        C < ∑ j ∈ J, (weight n (S j) - charge n (gates n j (U j)))) :
    RoughDiverges b := by
  intro C
  obtain ⟨N, hN⟩ := supply C
  refine ⟨N, ?_⟩
  intro n hn _ _
  obtain ⟨J, S, U, h, hd, hg⟩ := hN n hn
  exact hg.trans_le (aggregate n J S U h hd)

-- The first repeated odd multiple occurs exactly at the excluded boundary.
example : slot 12 3 = 3 ∧ 12 - 3 = 3 * 3 ∧ 12 - 3 ≠ slot 12 3 := by decide
-- Without oddness the smaller offset 3 already fails.
example : 9 - 6 = 3 ∧ 9 - 6 ≠ slot 9 3 := by decide

end Erdos460.OddBlocker

#print axioms Erdos460.OddBlocker.recover
#print axioms Erdos460.OddBlocker.balance
#print axioms Erdos460.OddBlocker.aggregate
#print axioms Erdos460.OddBlocker.divergence
