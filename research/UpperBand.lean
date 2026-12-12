import research.Delayed

/-! Upper-band reduction. All intervals of offsets are closed at both ends.
The sieve estimates in UpperBand.md are not hypotheses of these finite lemmas. -/

namespace Erdos460.Middle
open Finset

def offsetSlice (n L D : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter fun m => L ≤ n-m ∧ n-m ≤ D

def deepTest (n F m : ℕ) : Prop := m = 1 ∨ F * (n-m) < m.minFac

instance (n F m : ℕ) : Decidable (deepTest n F m) := by
  unfold deepTest
  infer_instance

/-- This set depends only on arithmetic, with no greedy input. -/
def deepBand (n L D F : ℕ) : Finset ℕ :=
  (offsetSlice n L D (Ico 1 n)).filter (deepTest n F)

def fringe (n L D F : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (offsetSlice n L D A).filter fun m => ¬ deepTest n F m

theorem deep_forced {n L D F : ℕ} (hf : 1 ≤ F) :
    deepBand n L D F ⊆ roughSet n := by
  intro m hm
  obtain ⟨hs,ht⟩ := mem_filter.mp hm
  have hi : m ∈ Ico 1 n := (mem_filter.mp hs).1
  have hr : Rough m (n-m) := by
    rcases ht with he | he
    · exact Or.inl he
    right
    intro p hp hd
    have hle : n-m ≤ F * (n-m) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (n-m) hf
    exact lt_of_lt_of_le (lt_of_le_of_lt hle he) (Nat.minFac_le_of_dvd hp.two_le hd)
  simpa only [roughSet, mem_filter] using And.intro hi hr

/-- The same decomposition works for either greedy convention. -/
theorem upper_split {b : Bool} {n F : ℕ} {A : Finset ℕ}
    (g : Greedy b n A) (hf : 1 ≤ F) (L D : ℕ) :
    weight n (offsetSlice n L D A) =
      weight n (deepBand n L D F) + weight n (fringe n L D F A) := by
  have he : (offsetSlice n L D A).filter (deepTest n F) = deepBand n L D F := by
    ext m
    constructor
    · intro hm
      obtain ⟨hs,ht⟩ := mem_filter.mp hm
      obtain ⟨ha,hr⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨g.1.1 ha,hr⟩,ht⟩
    intro hm
    have ha := rough_forced g (deep_forced hf hm)
    obtain ⟨hs,ht⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,(mem_filter.mp hs).2⟩,ht⟩
  rw [← he]
  unfold weight fringe
  exact (sum_filter_add_sum_filter_not (offsetSlice n L D A) (deepTest n F)
    (fun m => (1 : ℝ) / ((n-m : ℕ) : ℝ))).symm

/-- The cofactor of the least prime avoids every strictly smaller prime.
A repeated least prime is allowed. -/
theorem least_pair {n m : ℕ} (hm : m ≤ n) (h1 : m ≠ 1) :
    m.minFac.Prime ∧
    m = m.minFac * (n / m.minFac - (n-m) / m.minFac) ∧
    ∀ q : ℕ, q.Prime → q ∣ n / m.minFac - (n-m) / m.minFac → m.minFac ≤ q := by
  have hp := Nat.minFac_prime h1
  have hd := Nat.minFac_dvd m
  rw [quotient_index hm hp.pos hd, Nat.add_sub_cancel_left]
  refine ⟨hp, (Nat.mul_div_cancel' hd).symm, ?_⟩
  intro q hq hqd
  have hdiv : m / m.minFac ∣ m := ⟨m.minFac, by rw [Nat.mul_comm, Nat.mul_div_cancel' hd]⟩
  exact Nat.minFac_le_of_dvd hq.two_le (dvd_trans hqd hdiv)

theorem fringe_prime {n L D F m : ℕ} {A : Finset ℕ} (hm : m ∈ fringe n L D F A) :
    m.minFac.Prime ∧ m.minFac ≤ F * (n-m) ∧ m ∈ A := by
  obtain ⟨hs,ht⟩ := mem_filter.mp hm
  exact ⟨Nat.minFac_prime (fun he => ht (Or.inl he)),
    le_of_not_gt (fun h => ht (Or.inr h)), (mem_filter.mp hs).1⟩

/-- Any nonnegative per-prime upper envelope pays for the fringe once,
    even for a non-greedy pairwise-coprime selection. -/
theorem fringe_budget {n L D F : ℕ} {A P : Finset ℕ} (h : Admissible n A)
    (cost : ℕ → ℝ) (hn : ∀ p ∈ P, 0 ≤ cost p)
    (hc : ∀ m ∈ fringe n L D F A, m.minFac ∈ P ∧
      1 / ((n-m : ℕ) : ℝ) ≤ cost m.minFac) :
    weight n (fringe n L D F A) ≤ ∑ p ∈ P, cost p := by
  have hi : Set.InjOn Nat.minFac (fringe n L D F A : Set ℕ) := by
    intro m hm k hk he
    obtain ⟨hp,_,ha⟩ := fringe_prime hm
    have hb := (fringe_prime hk).2.2
    have hd : m.minFac ∣ k := by
      rw [he]
      exact Nat.minFac_dvd k
    by_contra hne
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,hp,Nat.minFac_dvd m,hd⟩) (h.2 ha hb hne)
  have hs : (fringe n L D F A).image Nat.minFac ⊆ P := by
    intro p hp
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
    exact (hc m hm).1
  unfold weight
  calc
    _ ≤ ∑ m ∈ fringe n L D F A, cost m.minFac := sum_le_sum (fun m hm => (hc m hm).2)
    _ = ∑ p ∈ (fringe n L D F A).image Nat.minFac, cost p := (sum_image (f := cost) hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => hn p hp)

/-- Equality at the factor cutoff is excluded. The unit is always included. -/
theorem upper_controls :
    23 ∈ deepBand 30 7 7 3 ∧ 23 ∉ deepBand 30 7 7 4 ∧
    1 ∈ deepBand 30 29 29 100 ∧ 23 ∉ deepBand 30 8 9 1 ∧
    169 ∈ fringe 210 41 41 1 {169} ∧
    210 / 13 - (210-169) / 13 = (13 : ℕ) ∧
    ¬ deepTest 20 3 15 ∧ ¬ deepTest 22 3 21 := by
  simp only [deepBand, fringe, offsetSlice, mem_filter, mem_Ico, mem_singleton]
  norm_num [deepTest]

end Erdos460.Middle

#print axioms Erdos460.Middle.deep_forced
#print axioms Erdos460.Middle.upper_split
#print axioms Erdos460.Middle.least_pair
#print axioms Erdos460.Middle.fringe_prime
#print axioms Erdos460.Middle.fringe_budget
#print axioms Erdos460.Middle.upper_controls
