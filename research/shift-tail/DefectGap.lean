import ShiftTailWeight

namespace Erdos460.Acquisition.ShiftTail

/-- Strip the factors shared with M from the small-prime wheel. -/
private theorem multiplier (M B : ℕ) :
    ∃ d : ℕ, 0 < d ∧ d ≤ (B+1)^B ∧ Nat.Coprime M d ∧
      ∀ q, Nat.Prime q → q ≤ B → ¬ q ∣ M → q ∣ d := by
  induction B with
  | zero => exact ⟨1, by decide, by decide, by simp, fun q h l => by have := h.pos; omega⟩
  | succ B ih =>
    obtain ⟨d,hd,hu,hc,ha⟩ := ih
    have hu' : d*(B+1) ≤ (B+1+1)^(B+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (hu.trans (Nat.pow_le_pow_left (by omega) _)) (by omega)
    by_cases h : Nat.Prime (B+1) ∧ ¬ (B+1) ∣ M
    · refine ⟨d*(B+1), by positivity, hu', hc.mul_right ((h.1.coprime_iff_not_dvd.mpr h.2).symm), ?_⟩
      intro q hq hl hm
      by_cases e : q = B+1
      · subst q
        exact dvd_mul_left _ _
      exact dvd_mul_of_dvd_left (ha q hq (by omega) hm) _
    · refine ⟨d, hd, (Nat.le_mul_of_pos_right d (by omega)).trans hu', hc, ?_⟩
      intro q hq hl hm
      apply ha q hq _ hm
      by_contra! he
      have : q=B+1 := by omega
      subst q
      exact h ⟨hq,hm⟩

private theorem recover {M s B Y p d : ℕ} {S : ℕ → Prop}
    (hG : Greedy (M+s) S) (hs : ¬ S s) (hM : Y < M)
    (hw : ∀ q, Nat.Prime q → B < q → q ≤ Y → q ∣ M)
    (hc : Nat.Coprime M d) (hd : 0 < d)
    (ha : ∀ q, Nat.Prime q → q ≤ B → ¬ q ∣ M → q ∣ d)
    (hp : Nat.Prime p) (hb : B < p) (hsp : s < p) (hy : s+d*p ≤ Y) :
    ∃ a, s < a ∧ a ≤ s+d*p ∧ S a ∧ p ∣ a-s := by
  have hpm := hw p hp hb (by have := Nat.le_mul_of_pos_left p hd; omega)
  have hmark : p ∣ M+s-(s+d*p) := by
    rw [show M+s-(s+d*p) = M-d*p by omega]
    exact Nat.dvd_sub hpm (dvd_mul_left _ _)
  have only : ∀ q, Prime q → q ≤ s+d*p → q ∣ M+s-(s+d*p) → q=p := by
    intro q hq hl ht
    have hq' := (prime_iff_natPrime _).mp hq
    rw [show M+s-(s+d*p) = M-d*p by omega] at ht
    have hm : q ∣ M := by
      by_contra hn
      have hsmall : q ≤ B := by
        by_contra! he
        exact hn (hw q hq' he (by omega))
      have he := Nat.dvd_add ht (dvd_mul_of_dvd_left (ha q hq' hsmall hn) p)
      rw [Nat.sub_add_cancel (by omega : d*p ≤ M)] at he
      exact hn he
    have he := Nat.dvd_sub hm ht
    rw [Nat.sub_sub_self (by omega : d*p ≤ M)] at he
    rcases hq'.dvd_mul.mp he with h|h
    · exact False.elim (Nat.not_coprime_of_dvd_of_dvd hq.1 hm h hc)
    exact prime_dvd_prime_eq ((prime_iff_natPrime _).mpr hp) hq h
  obtain ⟨a,hl,hsa,ht⟩ := isolated_owner_by hG (by omega) ((prime_iff_natPrime _).mpr hp) hmark only
  have he : s ≠ a := by intro h; exact hs (h ▸ hsa)
  have hlo : s < a := by
    by_contra! h
    have hdiv := Nat.dvd_sub ht hpm
    rw [show M+s-a-M=s-a by omega] at hdiv
    have := Nat.le_of_dvd (by omega : 0<s-a) hdiv
    omega
  refine ⟨a,hlo,hl,hsa,?_⟩
  have hdiv := Nat.dvd_sub hpm ht
  rwa [show M-(M+s-a)=a-s by omega] at hdiv

/-- All primes in just one sufficiently long interval suffice at a rejected center. -/
theorem defect_gap (B : ℕ) (C : ℝ) :
    ∃ Y > B, ∀ M > Y, (∀ q, Nat.Prime q → B < q → q ≤ Y → q ∣ M) →
      ∀ s ≤ B, ∀ S, Greedy (M+s) S → ¬ S s → C < prefixWeight S Y := by
  classical
  let D := (B+1)^B
  let L := B+D
  obtain ⟨K,hK⟩ := primeTail_diverges L (C*((D:ℝ)+1)+1)
  let Y := B+D*K+1
  refine ⟨Y, by unfold Y; omega, ?_⟩
  intro M hM hw s hs S hG hno
  obtain ⟨d,hd,hu,hc,ha⟩ := multiplier M B
  change d ≤ D at hu
  let P := (Finset.Icc (L+1) K).filter Nat.Prime
  have facts : ∀ p ∈ P, Nat.Prime p ∧ L < p ∧ p ≤ K := by
    intro p h
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp h
    obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hi
    exact ⟨hp,hl,hh⟩
  have hits : ∀ p ∈ P, ∃ a, s < a ∧ a ≤ s+d*p ∧ S a ∧ p ∣ a-s := by
    intro p h
    obtain ⟨hp,hl,hh⟩ := facts p h
    unfold L at hl
    have := Nat.mul_le_mul hu hh
    exact recover hG hno hM hw hc hd ha hp (by omega) (by omega) (by unfold Y; omega)
  choose! f hf using hits
  have inj : Set.InjOn f (P : Set ℕ) := by
    intro p hp q hq he
    obtain ⟨hpr,hl,_⟩ := facts p hp
    have hqpr := (facts q hq).1
    obtain ⟨h1,h2,_,k,hk⟩ := hf q hq
    have hdiv := (hf p hp).2.2.2
    rw [he,hk] at hdiv
    rcases hpr.dvd_mul.mp hdiv with h|h
    · exact prime_dvd_prime_eq ((prime_iff_natPrime _).mpr hqpr) ((prime_iff_natPrime _).mpr hpr) h
    have hkpos : 0 < k := by
      by_contra! hz
      simp [show k=0 by omega] at hk
      omega
    have hpk := Nat.le_of_dvd hkpos h
    have hkd : k ≤ d := by
      apply Nat.le_of_mul_le_mul_left _ hqpr.pos
      rw [Nat.mul_comm q d]
      omega
    unfold L at hl
    omega
  have sub : P.image f ⊆ (Finset.Icc 1 Y).filter S := by
    intro a ha'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨hl,hh,hsel,_⟩ := hf p hp
    have := Nat.mul_le_mul hu (facts p hp).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by unfold Y; omega⟩,hsel⟩
  calc
    C < primeTail L K / ((D:ℝ)+1) := by
      apply (lt_div_iff₀ (by positivity : 0 < (D:ℝ)+1)).mpr
      linarith [hK K le_rfl]
    _ = ∑ p ∈ P, (1/(p:ℝ))/((D:ℝ)+1) := by unfold primeTail P; rw [Finset.sum_div]
    _ ≤ ∑ p ∈ P, 1/(f p:ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hl,hh,_⟩ := hf p hp
      have hpl := (facts p hp).2.1
      unfold L at hpl
      have hbound : f p ≤ p*(D+1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p D]
        have := Nat.mul_le_mul_right p hu
        omega
      rw [div_div]
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < f p by omega)
      · exact_mod_cast hbound
    _ = ∑ a ∈ P.image f, 1/(a:ℝ) := (Finset.sum_image (f := fun a : ℕ => (1:ℝ)/a) inj).symm
    _ ≤ prefixWeight S Y := Finset.sum_le_sum_of_subset_of_nonneg sub (by intro a _ _; positivity)

#print axioms defect_gap

/-- A low full sum forces arbitrarily many distinct missing primes above
any prescribed floor, uniformly for every bounded rejected center. -/
theorem many_defects (k B : ℕ) (C : ℝ) :
    ∃ Y > B, ∀ M > Y, ∀ s ≤ B, ∀ S, Greedy (M+s) S → ¬ S s →
      prefixWeight S (M+s-1) ≤ C →
      ∃ T : Finset ℕ, T.card = k ∧
        ∀ q ∈ T, Nat.Prime q ∧ B < q ∧ q ≤ Y ∧ ¬ q ∣ M := by
  induction k generalizing B with
  | zero =>
    exact ⟨B+1, by omega, fun _ _ _ _ _ _ _ _ => ⟨∅, rfl, by simp⟩⟩
  | succ k ih =>
    obtain ⟨Z,hZ,hgap⟩ := defect_gap B C
    obtain ⟨Y,hY,ht⟩ := ih Z
    refine ⟨Y, by omega, ?_⟩
    intro M hM s hs S hG hno hlow
    obtain ⟨T,hcard,hT⟩ := ht M hM s (by omega) S hG hno hlow
    have miss : ∃ q, Nat.Prime q ∧ B < q ∧ q ≤ Z ∧ ¬ q ∣ M := by
      by_contra! hm
      exact (not_lt_of_ge ((prefixWeight_mono S (show Z ≤ M+s-1 by omega)).trans hlow))
        (hgap M (by omega) hm s hs S hG hno)
    obtain ⟨q,hq,hl,hu,hnd⟩ := miss
    have hn : q ∉ T := fun h => (not_lt_of_ge hu) (hT q h).2.1
    refine ⟨insert q T, by rw [Finset.card_insert_of_notMem hn,hcard], ?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | ht'
    · exact ⟨hq,hl,by omega,hnd⟩
    obtain ⟨hp',hl',hu',hd'⟩ := hT p ht'
    exact ⟨hp',by omega,hu',hd'⟩

#print axioms many_defects
end Erdos460.Acquisition.ShiftTail
