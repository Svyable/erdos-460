module
public import Finite

@[expose] public section
namespace Erdos460

/-- Gap-sensitive exclusion of medium blocking primes.
If a rough rejected hit is too early for every medium prime
owner (including initial zero), an above-band witness is necessary. -/
theorem rough_rejected_above_band {b : Bool} {n d z Y X : ℕ}
    {A : Finset ℕ} (hG : Greedy b n A)
    (hd : 0 < d) (hdn : d < n) (hdX : d < 2*X)
    (hnot : n-d ∉ A) (hr : Rough (n-d) z)
    (hUnavailable : ∀ p : ℕ, p.Prime → p ∣ n-d → z < p → p ≤ Y →
      (b=true → p ∣ n → 2*X ≤ p) ∧
      (∀ m ∈ A, p ∣ m → 2*X ≤ n-m+p)) :
    ∃ p : ℕ, p.Prime ∧ Y < p ∧ p ∣ n-d ∧
      ((b=true ∧ p ∣ n) ∨ ∃ m ∈ A, n-d < m ∧ p ∣ m) := by
  have hz : ∀ p : ℕ, p.Prime → p ∣ n-d → z < p := by
    intro p hp hpd
    rcases hr with h | h
    · exact (hp.not_dvd_one (by simpa only [h] using hpd)).elim
    · exact h p hp hpd
  by_contra hnone
  apply hnot
  apply hG.2.2 (n-d) (Finset.mem_Ico.mpr (by omega))
  · intro hb
    by_contra hc
    obtain ⟨p,hp,hpd,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    by_cases hY : Y < p
    · exact hnone ⟨p,hp,hY,hpd,Or.inl ⟨hb,hpn⟩⟩
    · have hgap := Nat.dvd_sub hpn hpd
      have hle : p ≤ n-(n-d) := Nat.le_of_dvd (by omega) hgap
      have hlate := (hUnavailable p hp hpd (hz p hp hpd) (by omega)).1 hb hpn
      omega
  · intro m hm hlt
    by_contra hc
    obtain ⟨p,hp,hpd,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    by_cases hY : Y < p
    · exact hnone ⟨p,hp,hY,hpd,Or.inr ⟨m,hm,hlt,hpm⟩⟩
    · have hmn := (Finset.mem_Ico.mp (hG.1.1 hm)).2
      have hgap := Nat.dvd_sub hpm hpd
      have hle : p ≤ m-(n-d) := Nat.le_of_dvd (by omega) hgap
      have hlate := (hUnavailable p hp hpd (hz p hp hpd) (by omega)).2 m hm hpm
      omega

/-- Count distinct covered hits, not incidences. Each hit outside K
has at least one medium witness in B. Summing all such prime capacities
can only overcount. No disjointness assumption is made. -/
theorem acquisition_deficit_card (R K B : Finset ℕ) (f : ℕ → ℕ → Bool)
    (hcover : ∀ d ∈ R, d ∈ K ∨ ∃ p ∈ B, f p d = true) :
    R.card ≤ K.card + ∑ p ∈ B, (R.filter (fun d => f p d = true)).card := by
  classical
  induction B using Finset.induction_on generalizing K with
  | empty =>
    have hsub : R ⊆ K := by
      intro d hd
      rcases hcover d hd with h | ⟨p,hp,_⟩
      · exact h
      · simp at hp
    simpa using Finset.card_le_card hsub
  | @insert p B hp ih =>
    let K' := K ∪ R.filter (fun d => f p d = true)
    have hcover' : ∀ d ∈ R, d ∈ K' ∨ ∃ q ∈ B, f q d = true := by
      intro d hd
      rcases hcover d hd with hk | ⟨q,hq,hf⟩
      · exact Or.inl (Finset.mem_union.mpr (Or.inl hk))
      · rcases Finset.mem_insert.mp hq with he | hq
        · subst q
          exact Or.inl (Finset.mem_union.mpr
            (Or.inr (Finset.mem_filter.mpr ⟨hd,hf⟩)))
        · exact Or.inr ⟨q,hq,hf⟩
    have hbound := ih K' hcover'
    have hk' : K'.card ≤ K.card + (R.filter (fun d => f p d = true)).card :=
      Finset.card_union_le _ _
    rw [Finset.sum_insert hp]
    omega

end Erdos460
