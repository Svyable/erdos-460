import research.GreedyExchange

/-!
# Weighted prime charges for a single-blocker exchange

Charge each additionally removed offset to one prime in an inserted translate.
Unlike a bound using only the number of removed offsets, this keeps the
individual reciprocal-prime charges for averaging over endpoints. The second
bound prices arbitrary inserted targets of a single blocker by its prime
divisors. The analytic estimates for the growth of these sums are separate.
-/

namespace Erdos460.Packed.Exchange
open Erdos460.Acquisition
open Classical

variable {n b D : ℕ} {F R : Finset ℕ} {S : ℕ → Prop}

/-- Each extra removal has a target-prime witness, with the prime no larger
than the removed offset. This uses the actual earlier-blocker uniqueness. -/
theorem Batch.charge_witness (H : Window n b D) (B : Batch n b D F) (hs : Greedy n S)
    {a : ℕ} (ha : S a) (hab : a ≠ b)
    (hc : ∃ d ∈ F, ¬ Nat.Coprime (n-d) (n-a)) :
    ∃ d ∈ F, ∃ q, Nat.Prime q ∧ D < q ∧ q ∣ n-d ∧ q ∣ n-a ∧ q ≤ a := by
  obtain ⟨d, hd, hda⟩ := hc
  obtain ⟨q, hq, hqd, hqa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hda
  have hqD : D < q := by
    by_contra! hle
    exact hab (unique_owner hs (Nat.prime_def.mp hq) ha (H.selected hs) hqa
      (B.common d hd q hq hle hqd))
  have hdna := (B.pack.valid d hd).2.1
  have hana := ((hs a).mp ha).1
  have had : d < a := by
    rcases lt_trichotomy d a with h | h | h
    · exact h
    · exact (B.rejected H hs hd (h.symm ▸ ha)).elim
    · exact (hab (B.unique H hs hd ha ⟨h,hda⟩)).elim
  have hsub := Nat.dvd_sub hqd hqa
  rw [show n-d-(n-a) = a-d by omega] at hsub
  exact ⟨d, hd, q, hq, hqD, hqd, hqa, (Nat.le_of_dvd (by omega) hsub).trans (Nat.sub_le _ _)⟩

/-- The extra removals cost at most the reciprocal-prime incidence sum
for the inserted targets. No exponential cutoff hypothesis is needed. -/
theorem Batch.weighted_removal_cost (H : Window n b D) (B : Batch n b D F)
    (hs : Greedy n S)
    (hr : ∀ a ∈ R, S a ∧ a ≠ b ∧ ∃ d ∈ F, ¬ Nat.Coprime (n-d) (n-a)) :
    mass R ≤ ∑ d ∈ F, ∑ q ∈ (n-d).primeFactors.filter (fun q => D < q), w q := by
  let Q := F.sigma (fun d => (n-d).primeFactors.filter (fun q => D < q))
  have h : ∀ a ∈ R, ∃ v ∈ Q, Nat.Prime v.2 ∧ v.2 ∣ n-a ∧ v.2 ≤ a := by
    intro a ha
    obtain ⟨d, hd, q, hq, hqD, hqd, hqa, hlea⟩ :=
      B.charge_witness H hs (hr a ha).1 (hr a ha).2.1 (hr a ha).2.2
    have hn : n-d ≠ 0 := (Nat.sub_pos_of_lt (B.pack.valid d hd).2.1).ne'
    refine ⟨⟨d,q⟩, Finset.mem_sigma.mpr ⟨hd,Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hq,hqd,hn⟩,hqD⟩⟩,hq,hqa,hlea⟩
  choose! f hm hf using h
  have hinj : Set.InjOn f ↑R := by
    intro a ha c hc he
    exact unique_owner hs (Nat.prime_def.mp (hf a ha).1) (hr a ha).1 (hr c hc).1
      (hf a ha).2.1 (by rw [he]; exact (hf c hc).2.1)
  unfold mass
  calc
    _ ≤ ∑ a ∈ R, w (f a).2 :=
      Finset.sum_le_sum fun a ha => wmono (hf a ha).1.pos (hf a ha).2.2
    _ = ∑ v ∈ R.image f, w v.2 := by rw [Finset.sum_image hinj]
    _ ≤ ∑ v ∈ Q, w v.2 := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
      exact hm a ha) (fun v _ _ => by unfold w; positivity)
    _ = _ := Finset.sum_sigma ..

/-- Distinct compatible targets that hit the same blocker use distinct
prime factors of its translate. Each offset is at least the blocker plus
the prime it uses. -/
theorem mass_le_blocker_prime_budget {T : ℕ → Prop} (ht : Packing n T) (hbn : b < n)
    (hF : ∀ d ∈ F, T d ∧ Hits n b d) :
    mass F ≤ ∑ q ∈ (n-b).primeFactors, w (b+q) := by
  have h : ∀ d ∈ F, ∃ q ∈ (n-b).primeFactors, q ∣ n-d ∧ b+q ≤ d := by
    intro d hd
    have hdn := (ht.valid d (hF d hd).1).2.1
    obtain ⟨hbd,hcop⟩ := (hF d hd).2
    obtain ⟨q,hq,hqd,hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hg := Nat.dvd_sub hqb hqd
    rw [show n-b-(n-d) = d-b by omega] at hg
    have hle := Nat.le_of_dvd (by omega : 0 < d-b) hg
    exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hqb,(Nat.sub_pos_of_lt hbn).ne'⟩,hqd,by omega⟩
  choose! f hm hf using h
  have hinj : Set.InjOn f ↑F := by
    intro d hd e he hde
    have hp := Nat.prime_of_mem_primeFactors (hm d hd)
    by_contra hne
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hf d hd).1
      (by rw [hde]; exact (hf e he).1)) (ht.apart d e (hF d hd).1 (hF e he).1 hne)
  unfold mass
  calc
    _ ≤ ∑ d ∈ F, w (b + f d) := Finset.sum_le_sum fun d hd =>
      wmono (Nat.add_pos_right _ (Nat.prime_of_mem_primeFactors (hm d hd)).pos) (hf d hd).2
    _ = ∑ q ∈ F.image f, w (b+q) := by rw [Finset.sum_image hinj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro q hq
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hq
      exact hm d hd) (fun q _ _ => by unfold w; positivity)

/-- Apply the budget directly to the existing exchange statement. -/
theorem Swap.gain_le_blocker_prime_budget {K L : ℕ} {T : ℕ → Prop}
    (X : Swap n b K L S T F R) (hs : Greedy n S) :
    total n (bill T) - greedyCost n S ≤
      (∑ q ∈ (n-b).primeFactors, w (b+q)) - w b := by
  have hm := mass_le_blocker_prime_budget X.packing ((hs b).mp X.selected).1
    (fun d hd => ⟨(X.added d hd).1,(X.added d hd).2.2.1⟩)
  have hr : 0 ≤ mass R := Finset.sum_nonneg fun a _ => by unfold w; positivity
  linarith [X.accounting]

#print axioms Batch.charge_witness
#print axioms Batch.weighted_removal_cost
#print axioms mass_le_blocker_prime_budget
#print axioms Swap.gain_le_blocker_prime_budget

end Erdos460.Packed.Exchange
