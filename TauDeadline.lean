module
public import Finite

@[expose] public section
namespace Erdos460

private theorem prime_dvd_semiprime_eq {r p q : ℕ}
    (hr : r.Prime) (hp : p.Prime) (hq : q.Prime)
    (hd : r ∣ p*q) : r=p ∨ r=q := by
  rcases hr.dvd_mul.mp hd with h | h
  · exact Or.inl ((hp.dvd_iff_eq hr.ne_one).mp h).symm
  · exact Or.inr ((hq.dvd_iff_eq hr.ne_one).mp h).symm

/-- If the owner of p is later than a semiprime hit p*q, then q was
already used by a strictly earlier positive owner or by initial zero. -/
theorem semiprime_delayed_owner {b : Bool} {n a d p q : ℕ}
    {A : Finset ℕ} (hG : Greedy b n A)
    (ha : a < n) (hsel : n-a ∈ A)
    (hp : p.Prime) (hq : q.Prime) (hpa : p ∣ n-a)
    (hd : 0 < d) (hda : d < a) (hm : n-d=p*q) :
    (b=true ∧ q ∣ n) ∨ ∃ m ∈ A, n-d < m ∧ q ∣ m := by
  have hpd : p ∣ n-d := by rw [hm]; exact dvd_mul_right p q
  have hnot : n-d ∉ A := by
    intro hs
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpd,hpa⟩)
      (hG.1.2 hs hsel (by omega))
  by_contra hnone
  apply hnot
  apply hG.2.2 (n-d) (Finset.mem_Ico.mpr (by omega))
  · intro hb
    by_contra hc
    obtain ⟨r,hr,hrd,hrn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    rw [hm] at hrd
    rcases prime_dvd_semiprime_eq hr hp hq hrd with he | he
    · subst r
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa,hrn⟩)
        (hG.2.1 (n-a) hsel hb)
    · subst r
      exact hnone (Or.inl ⟨hb,hrn⟩)
  · intro m hmem hlt
    by_contra hc
    obtain ⟨r,hr,hrd,hrm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    rw [hm] at hrd
    rcases prime_dvd_semiprime_eq hr hp hq hrd with he | he
    · subst r
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa,hrm⟩)
        (hG.1.2 hsel hmem (by omega))
    · subst r
      exact hnone (Or.inr ⟨m,hmem,hlt,hrm⟩)

/-- If q exceeds the hit offset, it cannot be an earlier blocker.
Hence a positive selected owner of p is no later than that hit. -/
theorem semiprime_large_cofactor_deadline {b : Bool} {n a d p q : ℕ}
    {A : Finset ℕ} (hG : Greedy b n A)
    (ha : a < n) (hsel : n-a ∈ A)
    (hp : p.Prime) (hq : q.Prime) (hpa : p ∣ n-a)
    (hd : 0 < d) (hdn : d < n) (hm : n-d=p*q)
    (hdq : d < q) : a ≤ d := by
  by_contra h
  have hda : d < a := by omega
  have hqd : q ∣ n-d := by rw [hm]; exact dvd_mul_left q p
  rcases semiprime_delayed_owner hG ha hsel hp hq hpa hd hda hm with
    ⟨_,hqn⟩ | ⟨m,hmem,hlt,hqm⟩
  · have hgap := Nat.dvd_sub hqn hqd
    have hle : q ≤ n-(n-d) := Nat.le_of_dvd (by omega) hgap
    omega
  · have hmn := (Finset.mem_Ico.mp (hG.1.1 hmem)).2
    have hgap := Nat.dvd_sub hqm hqd
    have hle : q ≤ m-(n-d) := Nat.le_of_dvd (by omega) hgap
    omega


/-- Every delayed hit has a distinct eligible blocking prime no larger
than the hit offset. The witness is either initial zero or an earlier
selected translate. No assumption that the cofactor is prime is needed. -/
theorem delayed_prime_eligible_blocker {b : Bool} {n a d p : ℕ}
    {A : Finset ℕ} (hG : Greedy b n A)
    (ha : a < n) (hsel : n-a ∈ A)
    (hp : p.Prime) (hpa : p ∣ n-a)
    (hd : 0 < d) (hda : d < a) (hpd : p ∣ n-d) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n-d ∧ q ≠ p ∧ q ≤ d ∧
      ((b=true ∧ q ∣ n) ∨ ∃ m ∈ A, n-d < m ∧ q ∣ m) := by
  have hnot : n-d ∉ A := by
    intro hs
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpd,hpa⟩)
      (hG.1.2 hs hsel (by omega))
  by_contra hnone
  apply hnot
  apply hG.2.2 (n-d) (Finset.mem_Ico.mpr (by omega))
  · intro hb
    by_contra hc
    obtain ⟨r,hr,hrd,hrn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hne : r ≠ p := by
      intro he
      subst r
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa,hrn⟩)
        (hG.2.1 (n-a) hsel hb)
    have hgap := Nat.dvd_sub hrn hrd
    have hrle : r ≤ n-(n-d) := Nat.le_of_dvd (by omega) hgap
    exact hnone ⟨r,hr,hrd,hne,by omega,Or.inl ⟨hb,hrn⟩⟩
  · intro m hmem hlt
    by_contra hc
    obtain ⟨r,hr,hrd,hrm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hne : r ≠ p := by
      intro he
      subst r
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa,hrm⟩)
        (hG.1.2 hsel hmem (by omega))
    have hmn := (Finset.mem_Ico.mp (hG.1.1 hmem)).2
    have hgap := Nat.dvd_sub hrm hrd
    have hrle : r ≤ m-(n-d) := Nat.le_of_dvd (by omega) hgap
    exact hnone ⟨r,hr,hrd,hne,by omega,Or.inr ⟨m,hmem,hlt,hrm⟩⟩

/-- Arithmetic deadline: if no distinct prime factor is small enough
to block the hit, the prime p is acquired no later than the hit. -/
theorem single_eligible_prime_deadline {b : Bool} {n a d p : ℕ}
    {A : Finset ℕ} (hG : Greedy b n A)
    (ha : a < n) (hsel : n-a ∈ A)
    (hp : p.Prime) (hpa : p ∣ n-a)
    (hd : 0 < d) (hpd : p ∣ n-d)
    (hOther : ∀ q : ℕ, q.Prime → q ∣ n-d → q ≠ p → d < q) :
    a ≤ d := by
  by_contra h
  have hda : d < a := by omega
  obtain ⟨q,hq,hqd,hne,hle,_⟩ :=
    delayed_prime_eligible_blocker hG ha hsel hp hpa hd hda hpd
  exact (not_lt_of_ge hle) (hOther q hq hqd hne)

/-- Finite weighted owner-cover dual: one common budget for each
selected owner, regardless of how many research routes charge a demand. -/
theorem owner_cover_dual (T S : Finset ℕ) (cover : ℕ → ℕ → Bool)
    (y cost : ℕ → ℝ)
    (hy : ∀ d ∈ T, 0 ≤ y d)
    (hcover : ∀ d ∈ T, ∃ a ∈ S, cover d a = true)
    (hcap : ∀ a ∈ S, (∑ d ∈ T.filter (fun d => cover d a = true), y d) ≤ cost a) :
    (∑ d ∈ T, y d) ≤ ∑ a ∈ S, cost a := by
  classical
  let f (d : ℕ) : ℕ := if hd : d ∈ T then Classical.choose (hcover d hd) else 0
  have hf : ∀ d ∈ T, f d ∈ S := by
    intro d hd
    simpa only [f, dif_pos hd] using (Classical.choose_spec (hcover d hd)).1
  have hc : ∀ d ∈ T, cover d (f d) = true := by
    intro d hd
    simpa only [f, dif_pos hd] using (Classical.choose_spec (hcover d hd)).2
  calc
    (∑ d ∈ T, y d) = ∑ a ∈ S, ∑ d ∈ T.filter (fun d => f d=a), y d :=
      (Finset.sum_fiberwise_of_maps_to hf y).symm
    _ ≤ ∑ a ∈ S, cost a := by
      apply Finset.sum_le_sum
      intro a ha
      apply le_trans _ (hcap a ha)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨hdt,hda⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨hdt, by simpa only [← hda] using hc d hdt⟩
      · intro d hd _
        exact hy d (Finset.mem_filter.mp hd).1


/-- Signed reservation prices can be combined with all nonnegative causal
demand charges. Each reservation index is mapped to exactly one selected
owner. No sign hypothesis is imposed on its price. -/
theorem owner_cover_signed_dual (T S F : Finset ℕ) (cover : ℕ → ℕ → Bool)
    (owner : ℕ → ℕ) (y price cost : ℕ → ℝ)
    (hy : ∀ d ∈ T, 0 ≤ y d)
    (hcover : ∀ d ∈ T, ∃ a ∈ S, cover d a = true)
    (howner : ∀ p ∈ F, owner p ∈ S)
    (hcap : ∀ a ∈ S,
      (∑ d ∈ T.filter (fun d => cover d a = true), y d) +
        (∑ p ∈ F.filter (fun p => owner p = a), price p) ≤ cost a) :
    (∑ d ∈ T, y d) + (∑ p ∈ F, price p) ≤ ∑ a ∈ S, cost a := by
  classical
  have h := owner_cover_dual T S cover y
    (fun a => cost a - ∑ p ∈ F.filter (fun p => owner p = a), price p)
    hy hcover (fun a ha => by
      have hh := hcap a ha
      linarith)
  have hp : (∑ a ∈ S, ∑ p ∈ F.filter (fun p => owner p = a), price p) =
      ∑ p ∈ F, price p :=
    Finset.sum_fiberwise_of_maps_to howner price
  rw [Finset.sum_sub_distrib, hp] at h
  linarith

/-- Injectively label a family of owners by prime factors in a finite
set of allowed labels. This is the finite counting step for small
least-prime factors and factor-separated witnesses. -/
theorem owner_prime_label_card_le {n : ℕ} {S P : Finset ℕ}
    (hA : Admissible n S) (label : ℕ → ℕ)
    (hlabel : ∀ m ∈ S, label m ∈ P ∧ (label m).Prime ∧ label m ∣ m) :
    S.card ≤ P.card := by
  classical
  apply Finset.card_le_card_of_injOn label
  · intro m hm
    exact (hlabel m hm).1
  · intro m hm k hk he
    by_contra hne
    have hcop := hA.2 hm hk hne
    have hp := (hlabel m hm).2.1
    have hpm := (hlabel m hm).2.2
    have hpk : label m ∣ k := by
      rw [he]
      exact (hlabel k hk).2.2
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨label m,hp,hpm,hpk⟩) hcop

/-- Signed reservation prices may be charged in addition to the
nonnegative cover dual because each reserved prime has exactly one
owner. No sign condition on price is necessary. -/
theorem owner_cover_dual_signed (T S F : Finset ℕ)
    (cover : ℕ → ℕ → Bool) (y cost price : ℕ → ℝ) (owner : ℕ → ℕ)
    (hy : ∀ d ∈ T, 0 ≤ y d)
    (hcover : ∀ d ∈ T, ∃ a ∈ S, cover d a = true)
    (howner : ∀ p ∈ F, owner p ∈ S)
    (hcap : ∀ a ∈ S,
      (∑ d ∈ T.filter (fun d => cover d a = true), y d) +
      (∑ p ∈ F.filter (fun p => owner p=a), price p) ≤ cost a) :
    (∑ d ∈ T, y d) + (∑ p ∈ F, price p) ≤ ∑ a ∈ S, cost a := by
  classical
  have h := owner_cover_dual T S cover y
    (fun a => cost a - ∑ p ∈ F.filter (fun p => owner p=a), price p)
    hy hcover (fun a ha => le_sub_iff_add_le.mpr (hcap a ha))
  rw [Finset.sum_sub_distrib, Finset.sum_fiberwise_of_maps_to howner price] at h
  exact le_sub_iff_add_le.mp h

end Erdos460
