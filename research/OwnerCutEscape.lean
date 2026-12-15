import SeedRetirement

/-! Arithmetic escape from a proposed cut of actual earlier owners.

The acquisition ledger is the strict anchored ledger. The mask only needs
prime labels small enough to cross an actual gap before H. Masked backward
packing without owner cuts is the subject of PR150; the conclusion here
excludes every owner in the specified cut, including the anchor.
-/
namespace Erdos460.OwnerCutEscape
open Erdos460.Acquisition Erdos460.SeedRetirement

/-- A prime label in the proposed cut is masked only when its owner and
gap permit it to block some row through H. No large factor is required. -/
def CutMask (tau : Nat → Nat) (C : Nat → Prop) (H D : Nat) : Prop :=
  ∀ r, Prime r → tau r < H → r ≤ H-tau r →
    (tau r = 0 ∨ C (tau r)) → r ∣ D

theorem cutMask_mono {tau : Nat → Nat} {C : Nat → Prop} {H h D : Nat}
    (hm : CutMask tau C H D) (hh : h ≤ H) : CutMask tau C h D := by
  intro r hr ht hg hc
  exact hm r hr (by omega) (by omega) hc

/-- Every prime blocking a rewind avoids the whole rewind stride. Thus
masking a complete owner cut forces a genuine positive owner outside it. -/
theorem shadow_cut_escape {n p b D j H : Nat} {tau : Nat → Nat}
    {C : Nat → Prop} (h : Ledger n tau) (hp : Prime p)
    (hb : tau p = b) (hbn : b < n) (hpD : p ∣ D)
    (hD : 0 < D) (hj : 0 < j) (hjb : j*D < b)
    (hH : b-j*D ≤ H) (hm : CutMask tau C H D) :
    ∃ r, Prime r ∧ r ∣ n-(b-j*D) ∧ ¬r ∣ D ∧
      0 < tau r ∧ tau r < b-j*D ∧ ¬C (tau r) ∧
      r ≤ b-j*D-tau r := by
  have hjD : 0 < j*D := Nat.mul_pos hj hD
  have hpb : p ∣ n-b := by
    have he := h.incidence p hp (by omega)
    rwa [hb] at he
  have hpd : p ∣ n-(b-j*D) := by
    rw [show n-(b-j*D) = (n-b)+j*D by omega]
    exact Nat.dvd_add hpb (Nat.dvd_trans hpD (Nat.dvd_mul_left D j))
  obtain ⟨r,hr,_,hrd,hrt,hrgap⟩ := delayed_gap h (by omega) hp hpd (by omega)
  have hrD : ¬r ∣ D := by
    intro he
    have hmul := Nat.dvd_trans he (Nat.dvd_mul_left D j)
    have hdiv := Nat.dvd_sub hrd hmul
    rw [show n-(b-j*D)-j*D = n-b by omega] at hdiv
    have hs := h.synchrony p r hp hr (by omega : tau p < n) (by simpa [hb] using hdiv)
    omega
  have hexcl : ¬(tau r = 0 ∨ C (tau r)) := by
    intro hc
    exact hrD (hm r hr (by omega) (by omega) hc)
  refine ⟨r,hr,hrd,hrD,?_,hrt,?_,hrgap⟩
  · by_cases hz : tau r = 0
    · exact False.elim (hexcl (Or.inl hz))
    · omega
  · exact fun hc => hexcl (Or.inr hc)

theorem prime_coprime_of_not_dvd {r D : Nat} (hr : Prime r) (hD : ¬r ∣ D) :
    Nat.Coprime r D := by
  apply (coprime_iff_no_common_prime (by have := hr.1; omega : 0 < r)).mpr
  intro q hq hqr hqd
  rcases hr.2 q hqr with h1 | he
  · have := hq.1
    omega
  · subst q
    exact hD hqd

/-- Distinct masked indices cannot use the same prime label. Owners are
allowed to repeat: the conclusion concerns labels, not owner times. -/
theorem rewind_labels_distinct {n b D t i j r : Nat}
    (hr : Prime r) (hrD : ¬r ∣ D) (hrt : t < r)
    (hij : i < j) (hjt : j ≤ t) (hjb : j*D ≤ b) (hbn : b < n)
    (hri : r ∣ n-(b-i*D)) (hrj : r ∣ n-(b-j*D)) : False := by
  have himul := Nat.mul_le_mul_right D (Nat.le_of_lt hij)
  have hd := Nat.dvd_sub hrj hri
  have he : n-(b-j*D)-(n-(b-i*D)) = (j-i)*D := by
    rw [Nat.sub_mul]
    omega
  rw [he,Nat.mul_comm] at hd
  have hdiv := (prime_coprime_of_not_dvd hr hrD).dvd_of_dvd_mul_left hd
  have hle := Nat.le_of_dvd (by omega : 0 < j-i) hdiv
  omega

/-- Every finite masked backward family has distinct prime labels at
positive owners outside the cut. The height condition remains explicit. -/
theorem cut_escape_family {n p b D t : Nat} {tau : Nat → Nat}
    {C : Nat → Prop} (h : Ledger n tau) (hp : Prime p)
    (hb : tau p = b) (hbn : b < n) (hpD : p ∣ D)
    (hD : 0 < D) (htb : t*D < b)
    (hm : CutMask tau C (b-D) D)
    (hs : ∀ r, Prime r → r ≤ t → r ∣ D)
    (js : List Nat) (hnd : js.Nodup)
    (hjs : ∀ j ∈ js, 0 < j ∧ j ≤ t) :
    ∃ f : Nat → Nat,
      (∀ j ∈ js, Prime (f j) ∧ f j ∣ n-(b-j*D) ∧ ¬f j ∣ D ∧
        t < f j ∧ 0 < tau (f j) ∧ tau (f j) < b-j*D ∧
        ¬C (tau (f j)) ∧ f j ≤ b-j*D-tau (f j)) ∧
      (js.map f).Nodup := by
  classical
  have hex : ∀ j ∈ js, ∃ r, Prime r ∧ r ∣ n-(b-j*D) ∧ ¬r ∣ D ∧
      t < r ∧ 0 < tau r ∧ tau r < b-j*D ∧ ¬C (tau r) ∧
      r ≤ b-j*D-tau r := by
    intro j hj
    have hj' := hjs j hj
    have hmul := Nat.mul_le_mul_right D hj'.2
    have hlow : D ≤ j*D := by
      have he := Nat.mul_le_mul_right D hj'.1
      simpa using he
    obtain ⟨r,hr,hrd,hrD,hpos,hrt,hcut,hgap⟩ :=
      shadow_cut_escape h hp hb hbn hpD hD hj'.1 (by omega) (by omega) hm
    have hrlarge : t < r := by
      by_cases hrle : r ≤ t
      · exact False.elim (hrD (hs r hr hrle))
      · omega
    exact ⟨r,hr,hrd,hrD,hrlarge,hpos,hrt,hcut,hgap⟩
  let f (j : Nat) := if hj : j ∈ js then Classical.choose (hex j hj) else 0
  have hf : ∀ j ∈ js, Prime (f j) ∧ f j ∣ n-(b-j*D) ∧ ¬f j ∣ D ∧
      t < f j ∧ 0 < tau (f j) ∧ tau (f j) < b-j*D ∧
      ¬C (tau (f j)) ∧ f j ≤ b-j*D-tau (f j) := by
    intro j hj
    simpa only [f,dite_eq_left hj] using Classical.choose_spec (hex j hj)
  refine ⟨f,hf,?_⟩
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hnd)
  intro i j hi hj hne he
  have hi' := hf i hi
  have hj' := hf j hj
  have hib := Nat.mul_le_mul_right D (hjs i hi).2
  have hjb := Nat.mul_le_mul_right D (hjs j hj).2
  by_cases hij : i < j
  · exact rewind_labels_distinct hi'.1 hi'.2.2.1 hi'.2.2.2.1 hij
      (hjs j hj).2 (by omega) hbn hi'.2.1 (he ▸ hj'.2.1)
  · exact rewind_labels_distinct hj'.1 hj'.2.2.1 hj'.2.2.2.1 (by omega : j<i)
      (hjs i hi).2 (by omega) hbn hj'.2.1 (he ▸ hi'.2.1)


/-- A cut containing every possible positive earlier owner cannot be
masked by a stride shorter than the selected source offset. -/
theorem closed_cut_forces_stride {n p b D : Nat} {tau : Nat → Nat}
    {C : Nat → Prop} (h : Ledger n tau) (hp : Prime p)
    (hb : tau p = b) (hbn : b < n) (hpD : p ∣ D) (hD : 0 < D)
    (hm : CutMask tau C (b-D) D)
    (hclosed : ∀ r, Prime r → 0 < tau r → tau r < b-D → C (tau r)) :
    b ≤ D := by
  by_cases hle : b ≤ D
  · exact hle
  · obtain ⟨r,hr,_,_,hpos,hrt,hcut,_⟩ :=
      shadow_cut_escape (j := 1) h hp hb hbn hpD hD (by decide)
        (by omega) (by omega) hm
    exact False.elim (hcut (hclosed r hr hpos (by simpa using hrt)))

#print axioms closed_cut_forces_stride
#print axioms cutMask_mono
#print axioms shadow_cut_escape
#print axioms prime_coprime_of_not_dvd
#print axioms rewind_labels_distinct
#print axioms cut_escape_family

end Erdos460.OwnerCutEscape
