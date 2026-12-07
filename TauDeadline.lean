module
public import Finite

@[expose] public section
namespace Erdos460

private theorem prime_dvd_semiprime_eq {r p q : ℕ}
    (hr : r.Prime) (hp : p.Prime) (hq : q.Prime)
    (hd : r ∣ p*q) : r=p ∨ r=q := by
  rcases hr.dvd_mul.mp hd with h | h
  · exact Or.inl ((hp.dvd_iff_eq hr.ne_one).mp h)
  · exact Or.inr ((hq.dvd_iff_eq hr.ne_one).mp h)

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

end Erdos460
