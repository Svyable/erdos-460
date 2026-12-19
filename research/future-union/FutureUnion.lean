import Finite

open scoped BigOperators

namespace Erdos460.FutureUnion

/-- Old translated integers still rough at a future endpoint. -/
noncomputable def old (n h : ℕ) : Finset ℕ := by
  classical
  exact (roughSet (n + h)).filter (fun m => m < n)

theorem old_antitone (n : ℕ) : Antitone (old n) := by
  classical
  intro a b hab m hm
  obtain ⟨hm, hmn⟩ := Finset.mem_filter.mp hm
  unfold roughSet at hm
  obtain ⟨hmb, hrough⟩ := Finset.mem_filter.mp hm
  have hp : 1 ≤ m := (Finset.mem_Ico.mp hmb).1
  apply Finset.mem_filter.mpr
  refine ⟨?_, hmn⟩
  unfold roughSet
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp, by omega⟩, ?_⟩
  rcases hrough with h | h
  · exact Or.inl h
  · exact Or.inr fun p hprime hdiv =>
      lt_of_le_of_lt (by omega) (h p hprime hdiv)

/-- A future family with no horizon below `a` contributes only old
integers already visible at horizon `a`. Partial certificates can still
be useful to certify this common subset. -/
theorem union_subset_earliest (n a : ℕ) (I : Finset ℕ) (h : ℕ → ℕ)
    (S : ℕ → Finset ℕ) (ha : ∀ i ∈ I, a ≤ h i)
    (hS : ∀ i ∈ I, S i ⊆ old n (h i)) :
    I.biUnion S ⊆ old n a := by
  classical
  intro m hm
  obtain ⟨i, hi, hmi⟩ := Finset.mem_biUnion.mp hm
  exact old_antitone n (ha i hi) (hS i hi hmi)

/-- Taking all complete old sets at several horizons gives exactly the
earliest old set, not a larger arithmetic contribution. -/
theorem union_eq_earliest (n : ℕ) (I : Finset ℕ) (h : ℕ → ℕ)
    (i : ℕ) (hi : i ∈ I) (hmin : ∀ j ∈ I, h i ≤ h j) :
    (I.biUnion (fun j => old n (h j))) = old n (h i) := by
  classical
  apply Finset.Subset.antisymm
  · exact union_subset_earliest n (h i) I h _ hmin (fun _ _ => le_rfl)
  · intro m hm
    exact Finset.mem_biUnion.mpr ⟨i, hi, hm⟩

theorem weight_le_earliest (n a : ℕ) (I : Finset ℕ) (h : ℕ → ℕ)
    (S : ℕ → Finset ℕ) (ha : ∀ i ∈ I, a ≤ h i)
    (hS : ∀ i ∈ I, S i ⊆ old n (h i)) :
    weight n (I.biUnion S) ≤ weight n (old n a) := by
  classical
  unfold weight
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (union_subset_earliest n a I h S ha hS) (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))

/-- An endpoint shift pays at most the harmonic sum of its newborn ages,
not its length. No distribution claim is used for these ages. -/
theorem shift_le_harmonic (n h : ℕ) :
    weight (n+h) (roughSet (n+h)) ≤
      weight n (roughSet n) + ∑ d ∈ Finset.Icc 1 h, (1 : ℝ) / d := by
  classical
  let S := (roughSet (n+h)).filter (fun m => ¬ m < n)
  have hm : ∀ m ∈ S, m < n+h := by
    intro m hm
    exact (Finset.mem_Ico.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2
  have hinj : Set.InjOn (fun m : ℕ => n+h-m) (S : Set ℕ) := by
    intro a ha b hb he
    have ha' := hm a ha
    have hb' := hm b hb
    change n+h-a = n+h-b at he
    omega
  have hS : weight (n+h) S ≤ ∑ d ∈ Finset.Icc 1 h, (1 : ℝ) / d := by
    unfold weight
    rw [← Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / d) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨m, hmem, rfl⟩ := Finset.mem_image.mp hd
      have hb := hm m hmem
      have ha := (Finset.mem_filter.mp hmem).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · exact fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hOld : weight (n+h) (old n h) ≤ weight n (roughSet n) := by
    calc
      weight (n+h) (old n h) ≤ weight n (old n h) := by
        unfold weight
        apply Finset.sum_le_sum
        intro m hm
        have hmn := (Finset.mem_filter.mp hm).2
        apply one_div_le_one_div_of_le
        · exact_mod_cast (show 0 < n-m by omega)
        · exact_mod_cast (show n-m ≤ n+h-m by omega)
      _ ≤ weight n (roughSet n) := by
        unfold weight
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          exact (Finset.mem_filter.mp (old_antitone n (Nat.zero_le h) hm)).1
        · exact fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hs : weight (n+h) (old n h) + weight (n+h) S =
      weight (n+h) (roughSet (n+h)) :=
    Finset.sum_filter_add_sum_filter_not (roughSet (n+h))
      (fun m => m < n) (fun m => (1 : ℝ) / ((n+h-m : ℕ) : ℝ))
  rw [← hs]
  exact add_le_add hOld hS

/-- A forward peak only has to beat the harmonic cost of the shift.
The open arithmetic task is to produce such peaks for every endpoint. -/
theorem harmonic_peak_closure
    (hp : ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K,
      ∃ h : ℕ, C + (∑ d ∈ Finset.Icc 1 h, (1 : ℝ) / d) <
        weight (n+h) (roughSet (n+h))) :
    ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, C < weight n (roughSet n) := by
  intro C
  obtain ⟨K, hK⟩ := hp C
  refine ⟨K, fun n hn => ?_⟩
  obtain ⟨h, hpeak⟩ := hK n hn
  have hcap := shift_le_harmonic n h
  exact (add_lt_add_iff_right _).mp (hpeak.trans_le hcap)

/-- A later singleton horizon can miss a real old integer. -/
theorem advance_can_lose : 2 ∈ old 3 0 ∧ 2 ∉ old 3 1 := by
  classical
  constructor
  · apply Finset.mem_filter.mpr
    refine ⟨?_, by decide⟩
    unfold roughSet
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by decide, by decide⟩, ?_⟩
    exact Or.inr (fun p hp _ => hp.one_lt)
  · intro hm
    obtain ⟨hr, _⟩ := Finset.mem_filter.mp hm
    unfold roughSet at hr
    rcases (Finset.mem_filter.mp hr).2 with hf | hf
    · omega
    · have hbad := hf 2 Nat.prime_two (dvd_refl 2)
      omega

end Erdos460.FutureUnion

#print axioms Erdos460.FutureUnion.old_antitone
#print axioms Erdos460.FutureUnion.union_eq_earliest
#print axioms Erdos460.FutureUnion.weight_le_earliest
#print axioms Erdos460.FutureUnion.advance_can_lose
#print axioms Erdos460.FutureUnion.shift_le_harmonic
#print axioms Erdos460.FutureUnion.harmonic_peak_closure
