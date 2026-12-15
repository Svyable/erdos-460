import TargetDebt

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace Erdos460.HalfRough
open Finset

/-- The proposed targets are strict, anchor eligible, and mutually compatible.
Unlike ValidTargets, this does not assume that any target is selected. -/
def CompatibleFamily (n : ℕ) (T : Finset ℕ) : Prop :=
  ∀ t ∈ T, 0 < t ∧ t < n ∧ Nat.Coprime (n-t) n ∧
    TargetSafe n (fun a => a ∈ T) t

/-- Two kinds of compulsory rows in a proposed exact selection profile U:
a missed target, or an earlier anchor-eligible shadow of an accepted target.
Shadows precede ALL proposed targets, not merely one accepted target. -/
def ProfileDebt (n : ℕ) (T U : Finset ℕ) (b : ℕ) : Prop :=
  (b ∈ T ∧ b ∉ U) ∨
  (0 < b ∧ b < n ∧ Nat.Coprime (n-b) n ∧
    (∀ t ∈ T, b < t) ∧ ¬ TargetSafe n (fun a => a ∈ U) b)

/-- All arithmetic possibilities for paying the debt, at the same n.
The mask retains compatibility with every accepted target.
The owner is outside the whole proposed target inventory, so its
weight is not charged again in the accepted target sum. -/
def ProfileSupport (n : ℕ) (T U : Finset ℕ) (b c : ℕ) : Prop :=
  0 < c ∧ c < b ∧ c ∉ T ∧ Nat.Coprime (n-c) n ∧
    TargetSafe n (fun a => a ∈ U) c ∧ ¬ Nat.Coprime (n-b) (n-c)

noncomputable def actualProfile (B : ℕ → Prop) (T : Finset ℕ) : Finset ℕ := by
  classical
  exact T.filter B

theorem mem_actualProfile {B : ℕ → Prop} {T : Finset ℕ} {a : ℕ} :
    a ∈ actualProfile B T ↔ a ∈ T ∧ B a := by
  classical
  simp [actualProfile]

/-- Every row in the arithmetic-only debt inventory has a genuine earlier
selected payer outside T, under the actual profile (not under an arbitrary
compatible assignment). -/
theorem profile_debt_paid {n b : ℕ} {B : ℕ → Prop} {T : Finset ℕ}
    (hG : Greedy true n B) (hT : CompatibleFamily n T)
    (hb : ProfileDebt n T (actualProfile B T) b) :
    ∃ c, B c ∧ ProfileSupport n T (actualProfile B T) b c := by
  have hU : ∀ t, t ∈ actualProfile B T → B t :=
    fun t ht => (mem_actualProfile.mp ht).2
  have hUb : ∀ t, t ∈ actualProfile B T → t ∈ T :=
    fun t ht => (mem_actualProfile.mp ht).1
  have hbdata : 0 < b ∧ b < n ∧ Nat.Coprime (n-b) n ∧ ¬ B b := by
    rcases hb with ⟨hbT,hbU⟩ | ⟨hp,hn,hanchor,_,hs⟩
    · obtain ⟨hp,hn,ha,_⟩ := hT b hbT
      exact ⟨hp,hn,ha,fun h => hbU (mem_actualProfile.mpr ⟨hbT,h⟩)⟩
    · exact ⟨hp,hn,hanchor,fun h => hs (actual_selected_safe hG hU h)⟩
  obtain ⟨hbp,hbn,hanchor,hnot⟩ := hbdata
  have hfail : ¬ ∀ c < b, Active true B c → Nat.Coprime (n-b) (n-c) :=
    fun h => hnot ((hG b).mpr ⟨hbp,hbn,h⟩)
  push Not at hfail
  obtain ⟨c,hcb,hactive,hconflict⟩ := hfail
  have hBc : B c := by
    rcases hactive with h | ⟨_,hz⟩
    · exact h
    · exact False.elim (hconflict (by simpa [hz] using hanchor))
  have hcp := ((hG c).mp hBc).1
  have hca : Nat.Coprime (n-c) n := by
    simpa using (((hG c).mp hBc).2.2 0 hcp (Or.inr ⟨rfl,rfl⟩))
  have hcT : c ∉ T := by
    intro hct
    rcases hb with ⟨hbt,_⟩ | ⟨_,_,_,hfuture,_⟩
    · exact hconflict ((hT b hbt).2.2.2 c hct (by omega))
    · have := hfuture c hct
      omega
  exact ⟨c,hBc,hcp,hcb,hcT,hca,actual_selected_safe hG hU hBc,hconflict⟩

/-- Arithmetic-only fractional debt certificate for a given target profile.
Q is any chosen finite subinventory of compulsory debts. Each hypothetical
external owner has one reciprocal capacity shared over ALL its possible
rows; no independence or distinct-owner assumption is made. -/
noncomputable def ProfileCertificate (n : ℕ) (T U Q : Finset ℕ) (w : ℕ → ℚ) : Prop := by
  classical
  exact (∀ b ∈ Q, ProfileDebt n T U b ∧ 0 ≤ w b) ∧
    ∀ c, 0 < c → c < n → c ∉ T →
    (∑ b ∈ Q, if ProfileSupport n T U b c then w b else 0) ≤ (1:ℚ)/c

noncomputable def selectedInventory (n : ℕ) (B : ℕ → Prop) : Finset ℕ := by
  classical
  exact (range n).filter B

theorem mem_selectedInventory {n a : ℕ} {B : ℕ → Prop} :
    a ∈ selectedInventory n B ↔ a < n ∧ B a := by
  classical
  simp [selectedInventory]

noncomputable def prefixInventory (n : ℕ) (B : ℕ → Prop) (D : ℕ) : Finset ℕ :=
  (selectedInventory n B).filter (fun a => a ≤ D)

theorem mem_prefixInventory {n D a : ℕ} {B : ℕ → Prop} :
    a ∈ prefixInventory n B D ↔ a ≤ D ∧ a < n ∧ B a := by
  simp [prefixInventory,mem_selectedInventory]
  tauto

theorem profile_debt_le_cutoff {n D b : ℕ} {T U : Finset ℕ}
    (hU : U ⊆ T) (hTD : ∀ t ∈ T, t ≤ D)
    (hb : ProfileDebt n T U b) : b ≤ D := by
  rcases hb with ⟨ht,_⟩ | ⟨_,_,_,hfuture,hunsafe⟩
  · exact hTD b ht
  · by_contra! hn
    apply hunsafe
    intro t ht _
    have := hfuture t (hU ht)
    have := hTD t (hU ht)
    omega

/-- One actual profile gives the joint lower bound: the weight of the
accepted targets plus the entire fractional debt certificate. -/
theorem profile_joint_bound_prefix {n D : ℕ} {B : ℕ → Prop} {T Q : Finset ℕ} {w : ℕ → ℚ}
    (hG : Greedy true n B) (hT : CompatibleFamily n T)
    (hTD : ∀ t ∈ T, t ≤ D)
    (hC : ProfileCertificate n T (actualProfile B T) Q w) :
    (∑ t ∈ actualProfile B T, (1:ℚ)/t) + (∑ b ∈ Q, w b) ≤
      ∑ a ∈ prefixInventory n B D, (1:ℚ)/a := by
  classical
  let U := actualProfile B T
  let S := prefixInventory n B D
  let E := S \ T
  have hUS : U ⊆ S := by
    intro a ha
    have hb := (mem_actualProfile.mp ha).2
    exact mem_prefixInventory.mpr ⟨hTD a (mem_actualProfile.mp ha).1,((hG a).mp hb).2.1,hb⟩
  have hUE : Disjoint U E := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha he
    exact (Finset.mem_sdiff.mp he).2 (mem_actualProfile.mp ha).1
  have hparts : U ∪ E = S := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_union.mp ha with hu | he
      · exact hUS hu
      · exact (Finset.mem_sdiff.mp he).1
    · intro ha
      by_cases ht : a ∈ T
      · exact Finset.mem_union.mpr (Or.inl
          (mem_actualProfile.mpr ⟨ht,(mem_prefixInventory.mp ha).2.2⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨ha,ht⟩))
  have hrow : ∀ b ∈ Q, w b ≤ ∑ c ∈ E,
      if ProfileSupport n T U b c then w b else 0 := by
    intro b hb
    obtain ⟨hdebt,hw⟩ := hC.1 b hb
    obtain ⟨c,hBc,hs⟩ := profile_debt_paid hG hT hdebt
    have hbD := profile_debt_le_cutoff (fun _ h => (mem_actualProfile.mp h).1) hTD hdebt
    have hcD : c ≤ D := by have := hs.2.1; omega
    have hcE : c ∈ E := Finset.mem_sdiff.mpr
      ⟨mem_prefixInventory.mpr ⟨hcD,((hG c).mp hBc).2.1,hBc⟩,hs.2.2.1⟩
    calc
      w b = (if ProfileSupport n T U b c then w b else 0) := by simp [U,hs]
      _ ≤ _ := Finset.single_le_sum
        (f := fun d => if ProfileSupport n T U b d then w b else 0)
        (fun d _ => by by_cases h : ProfileSupport n T U b d
                       · rw [if_pos h]; exact hw
                       · rw [if_neg h]) hcE
  have hcap : ∀ c ∈ E, (∑ b ∈ Q,
      if ProfileSupport n T U b c then w b else 0) ≤ (1:ℚ)/c := by
    intro c hc
    obtain ⟨hcS,hcT⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨_,hcn,hBc⟩ := mem_prefixInventory.mp hcS
    exact hC.2 c ((hG c).mp hBc).1 hcn hcT
  have hsum : (∑ b ∈ Q, w b) ≤ ∑ c ∈ E, (1:ℚ)/c := by
    calc
      _ ≤ ∑ b ∈ Q, ∑ c ∈ E, if ProfileSupport n T U b c then w b else 0 :=
        Finset.sum_le_sum hrow
      _ = ∑ c ∈ E, ∑ b ∈ Q, if ProfileSupport n T U b c then w b else 0 :=
        Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum hcap
  calc
    _ ≤ (∑ t ∈ U, (1:ℚ)/t) + ∑ c ∈ E, (1:ℚ)/c := add_le_add_right hsum _
    _ = ∑ a ∈ U ∪ E, (1:ℚ)/a := (Finset.sum_union hUE).symm
    _ = _ := by rw [hparts]

theorem prefix_eq_full (n : ℕ) (B : ℕ → Prop) :
    prefixInventory n B n = selectedInventory n B := by
  ext a
  rw [mem_prefixInventory,mem_selectedInventory]
  exact ⟨fun h => h.2, fun h => ⟨h.1.le,h⟩⟩

theorem profile_joint_bound {n : ℕ} {B : ℕ → Prop} {T Q : Finset ℕ} {w : ℕ → ℚ}
    (hG : Greedy true n B) (hT : CompatibleFamily n T)
    (hC : ProfileCertificate n T (actualProfile B T) Q w) :
    (∑ t ∈ actualProfile B T, (1:ℚ)/t) + (∑ b ∈ Q, w b) ≤
      ∑ a ∈ selectedInventory n B, (1:ℚ)/a := by
  have h := profile_joint_bound_prefix (D:=n) hG hT
    (fun t ht => ((hT t ht).2.1).le) hC
  rwa [prefix_eq_full] at h

/-- A finite minimax certificate avoids assuming that any future target
is selected. It must cover EVERY possible profile, including the empty
one. Each profile can choose a different debt inventory and credits. -/
def ProfileLowerCertificate (n : ℕ) (T : Finset ℕ) (L : ℚ) : Prop :=
  ∀ U : Finset ℕ, U ⊆ T →
    ∃ Q : Finset ℕ, ∃ w : ℕ → ℚ, ProfileCertificate n T U Q w ∧
      L ≤ (∑ t ∈ U, (1:ℚ)/t) + ∑ b ∈ Q, w b

theorem profile_lower_bound {n : ℕ} {B : ℕ → Prop} {T : Finset ℕ} {L : ℚ}
    (hG : Greedy true n B) (hT : CompatibleFamily n T)
    (hL : ProfileLowerCertificate n T L) :
    L ≤ ∑ a ∈ selectedInventory n B, (1:ℚ)/a := by
  have hU : actualProfile B T ⊆ T := fun _ h => (mem_actualProfile.mp h).1
  obtain ⟨Q,w,hC,hbound⟩ := hL (actualProfile B T) hU
  exact hbound.trans (profile_joint_bound hG hT hC)

theorem profile_lower_bound_prefix {n D : ℕ} {B : ℕ → Prop} {T : Finset ℕ} {L : ℚ}
    (hG : Greedy true n B) (hT : CompatibleFamily n T)
    (hTD : ∀ t ∈ T, t ≤ D)
    (hL : ProfileLowerCertificate n T L) :
    L ≤ ∑ a ∈ prefixInventory n B D, (1:ℚ)/a := by
  have hU : actualProfile B T ⊆ T := fun _ h => (mem_actualProfile.mp h).1
  obtain ⟨Q,w,hC,hbound⟩ := hL (actualProfile B T) hU
  exact hbound.trans (profile_joint_bound_prefix hG hT hTD hC)

/-- Deep rough targets have NO backward shadows. This records the exact
limit of the previous backward-debt mechanism, rather than treating
the forced deep band as a supply of debts. -/
theorem deep_no_backward_shadow {n a b F : ℕ}
    (hb : b < a) (han : a < n) (hF : 1 ≤ F)
    (hdeep : ∀ p, p.Prime → p ∣ n-a → F*a < p) :
    Nat.Coprime (n-b) (n-a) := by
  by_contra hbad
  obtain ⟨p,hp,hpb,hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hpd : p ∣ a-b := by
    rw [← show (n-b)-(n-a)=a-b by omega]
    exact Nat.dvd_sub hpb hpa
  have hle := Nat.le_of_dvd (by omega : 0 < a-b) hpd
  have hmul : a ≤ F*a := by
    simpa using Nat.mul_le_mul_right a hF
  have := hdeep p hp hpa
  omega

theorem deep_family_safe_before {n b F : ℕ} {T : Finset ℕ}
    (hF : 1 ≤ F) (hT : ∀ t ∈ T, b < t ∧ t < n ∧
      ∀ p, p.Prime → p ∣ n-t → F*t < p) :
    TargetSafe n (fun a => a ∈ T) b := by
  intro t ht _
  obtain ⟨hbt,htn,hdeep⟩ := hT t ht
  exact deep_no_backward_shadow hbt htn hF hdeep

/-- Prefix certificates and an arbitrary strict deep band at the SAME
endpoint are additive. Deep rows are forced, and neither a target
nor any hypothetical prefix debt owner can occur in the deep band. -/
theorem profile_plus_deep {n D F : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (T R : Finset ℕ) (L : ℚ)
    (hT : CompatibleFamily n T) (hTD : ∀ t ∈ T, t ≤ D)
    (hL : ProfileLowerCertificate n T L) (hF : 1 ≤ F)
    (hR : ∀ a ∈ R, D < a ∧ a < n ∧
       ∀ p, p.Prime → p ∣ n-a → F*a < p) :
    L + (∑ a ∈ R, (1:ℚ)/a) ≤ ∑ a ∈ selectedInventory n B, (1:ℚ)/a := by
  classical
  let P := prefixInventory n B D
  have hRsub : R ⊆ selectedInventory n B := by
    intro a ha
    obtain ⟨hDa,han,hdeep⟩ := hR a ha
    apply mem_selectedInventory.mpr
    refine ⟨han,(hG a).mpr ⟨by omega,han,?_⟩⟩
    intro b hb _
    exact (deep_no_backward_shadow hb han hF hdeep).symm
  have hPsub : P ⊆ selectedInventory n B := by
    intro a ha
    obtain ⟨_,han,hBa⟩ := mem_prefixInventory.mp ha
    exact mem_selectedInventory.mpr ⟨han,hBa⟩
  have hd : Disjoint P R := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    have := (mem_prefixInventory.mp ha).1
    have := (hR a hb).1
    omega
  calc
    _ ≤ (∑ a ∈ P, (1:ℚ)/a) + ∑ a ∈ R, (1:ℚ)/a :=
      add_le_add_left (profile_lower_bound_prefix hG hT hTD hL) _
    _ = ∑ a ∈ P ∪ R, (1:ℚ)/a := (Finset.sum_union hd).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hPsub hRsub)
      (fun a _ _ => by positivity)

#print axioms mem_prefixInventory
#print axioms profile_debt_le_cutoff
#print axioms profile_joint_bound_prefix
#print axioms prefix_eq_full
#print axioms profile_lower_bound_prefix
#print axioms profile_plus_deep
#print axioms mem_actualProfile
#print axioms profile_debt_paid
#print axioms mem_selectedInventory
#print axioms profile_joint_bound
#print axioms profile_lower_bound
#print axioms deep_no_backward_shadow
#print axioms deep_family_safe_before

end Erdos460.HalfRough
