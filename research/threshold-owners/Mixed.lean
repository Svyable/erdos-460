-- SPDX-License-Identifier: MIT
import Hybrid
set_option autoImplicit false
namespace Erdos460.Threshold
open Acquisition ForcedDescent
variable {I P : Finset ℕ} {u : ℕ → ℕ} {T : ℕ → Finset ℕ}
  {n : ℕ} {S : ℕ → Prop}

/- The requested criterion may vary from offset to offset. -/
open scoped Classical in
noncomputable def Goal (n : ℕ) (S R : ℕ → Prop) (d : ℕ) : Prop :=
  if R d then Forced n d else S d

/-- Every lost target is either rejected, or itself a selected owner whose
first residue was rejected. The latter option is only available to rough queries. -/
def Risk (n : ℕ) (S R : ℕ → Prop) (I : Finset ℕ) (u : ℕ → ℕ)
    (T : ℕ → Finset ℕ) (i p d : ℕ) : Prop :=
  Possible n n S I u T i p d ∨
  (R d ∧ p ≤ d ∧ p ∣ n-d ∧ 0 < n%p ∧ ¬ Forced n (n%p) ∧
    ∀ j ∈ I, i < j → ∀ e ∈ T j, Nat.Coprime (n-e) (n-d))

theorem forced_selected (hs : Greedy n S) {d : ℕ} (hf : Forced n d) : S d :=
  (hs d).mpr ⟨hf.2.1,fun a ha _ => (forced_iff_all_earlier hf.1 hf.2.1).mp hf a ha⟩

/-- No switch restriction and no full-prefix rough tests. Use actual selected
owners in all bands. The witness prime is chosen after deciding selection. -/
theorem mixed_charges (hs : Greedy n S) (hu : Monotone u) (R : ℕ → Prop)
    (targets : ∀ i ∈ I, ∀ d ∈ T i, Inside u i d ∧ d < n ∧ OpenAt n n S (u i) d)
    (labels : ∀ i ∈ I, ∀ d ∈ T i, ∀ p, Acquisition.Prime p → p ≤ d → p ∣ n-d → p ∈ P) :
    Charges I P u (owner n S) T (Goal n S R) (Risk n S R I u T) := by
  classical
  intro i hi d hd lose
  obtain ⟨band,dn,_⟩ := targets i hi d hd
  by_cases sd : S d
  · have rd : R d := by
      by_contra h
      exact lose (by simp [Goal,h,sd])
    have bad : ¬ Forced n d := by simpa [Goal,rd] using lose
    have dp : 0 < d := Nat.zero_lt_of_lt band.1
    have fail := (forced_iff_rough dp dn).not.mp bad
    push Not at fail
    obtain ⟨p,hp,hpd,le⟩ := fail
    have eq := (owner_spec hs (show Acquisition.Prime p from hp) dn).mpr ⟨sd,hpd⟩
    have two := hp.1
    have lt := Nat.mod_lt n (by omega : 0 < p)
    have hrp : p ∣ n-n%p := by
      refine ⟨n/p,?_⟩
      have := Nat.mod_add_div n p
      omega
    have reject : ¬ S (n%p) := by
      intro sr
      have := unique_owner hs (show Acquisition.Prime p from hp) sr sd hrp hpd
      omega
    have pos : 0 < n%p := by
      by_contra! h
      have e : n%p = 0 := by omega
      exact reject (e.symm ▸ greedy_zero hs (by omega))
    refine ⟨p,labels i hi d hd p hp le hpd,by rw [eq]; exact band,
      Or.inr ⟨rd,le,hpd,pos,fun h => reject (forced_selected hs h),?_⟩⟩
    intro j hj hij e he
    exact (targets j hj e he).2.2 d (band.2.trans (hu (show i+1 ≤ j from hij))) (.inl sd)
  · have rej : ¬ Win n n S d := by simp [Win,dn.le,sd]
    obtain ⟨p,hp,ha,hposs⟩ := hybrid_charges hs hu targets labels i hi d hd rej
    exact ⟨p,hp,by simpa [clock,owner_bounded hs p] using ha,Or.inl hposs⟩

end Erdos460.Threshold
