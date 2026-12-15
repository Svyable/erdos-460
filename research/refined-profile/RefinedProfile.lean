import ProfileDebt

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000

namespace Erdos460.HalfRough
open Finset
open scoped Classical

/-- The complete arithmetic carrier of positive, strict, anchor-eligible
rows through the SAME cutoff. The inventory need not be pairwise coprime. -/
def PrefixEligible (n D b : ℕ) : Prop :=
  0 < b ∧ b < n ∧ b ≤ D ∧ Nat.Coprime (n-b) n

noncomputable def eligibleInventory (n D : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter (PrefixEligible n D)

theorem mem_eligibleInventory {n D b : ℕ} :
    b ∈ eligibleInventory n D ↔ PrefixEligible n D b := by
  classical
  simp only [eligibleInventory, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨h.2.1,h⟩⟩

def EarlierPaid (n : ℕ) (U : Finset ℕ) (b : ℕ) : Prop :=
  ∃ c ∈ U, c < b ∧ ¬ Nat.Coprime (n-b) (n-c)

/-- A rejected target or a shadow of an accepted target is external debt
ONLY when no earlier accepted target already pays it. No requirement
that shadows precede the whole inventory, and no compatibility of T. -/
def RefinedDebt (n D : ℕ) (T U : Finset ℕ) (b : ℕ) : Prop :=
  PrefixEligible n D b ∧
    ((b ∈ T ∧ b ∉ U) ∨ ¬ TargetSafe n (fun a => a ∈ U) b) ∧
    ¬ EarlierPaid n U b

noncomputable def profileMass (A : Finset ℕ) : ℚ :=
  ∑ a ∈ A, (1:ℚ)/a

theorem profileMass_nonneg (A : Finset ℕ) : 0 ≤ profileMass A := by
  unfold profileMass
  exact Finset.sum_nonneg (fun _ _ => by positivity)

noncomputable def RefinedCertificate (n D : ℕ) (T U Q : Finset ℕ)
    (w : ℕ → ℚ) : Prop := by
  classical
  exact (∀ b ∈ Q, RefinedDebt n D T U b ∧ 0 ≤ w b) ∧
    ∀ c, 0 < c → c < n → c ∉ T →
      (∑ b ∈ Q, if ProfileSupport n T U b c then w b else 0) ≤ (1:ℚ)/c

/-- Only the hypothesized ACCEPTED subfamily must be compatible.
Every such profile is certified, including the empty profile. -/
def RefinedLowerCertificate (n D : ℕ) (T : Finset ℕ) (L : ℚ) : Prop :=
  ∀ U : Finset ℕ, U ⊆ T → CompatibleFamily n U →
    ∃ Q : Finset ℕ, ∃ w : ℕ → ℚ, RefinedCertificate n D T U Q w ∧
      L ≤ profileMass U + ∑ b ∈ Q, w b

theorem actual_anchor {n : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) {a : ℕ} (ha : B a) :
    Nat.Coprime (n-a) n := by
  simpa using (((hG a).mp ha).2.2 0 ((hG a).mp ha).1 (Or.inr ⟨rfl,rfl⟩))

theorem actual_profile_compatible {n : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (T : Finset ℕ) :
    CompatibleFamily n (actualProfile B T) := by
  intro a ha
  have hB := (mem_actualProfile.mp ha).2
  have h := (hG a).mp hB
  exact ⟨h.1,h.2.1,actual_anchor hG hB,
    actual_selected_safe hG (fun t ht => (mem_actualProfile.mp ht).2) hB⟩

/-- On the actual profile, each compulsory debt has a positive selected
payer outside T. If a rejected target is already paid inside U it is
NOT an external debt. This permits conflicting proposed targets. -/
theorem refined_debt_paid {n D b : ℕ} {B : ℕ → Prop} {T : Finset ℕ}
    (hG : Greedy true n B)
    (hb : RefinedDebt n D T (actualProfile B T) b) :
    ∃ c, B c ∧ ProfileSupport n T (actualProfile B T) b c := by
  obtain ⟨⟨hbp,hbn,_,hanchor⟩,hforbid,hunpaid⟩ := hb
  have hnot : ¬ B b := by
    intro hB
    rcases hforbid with ⟨hbT,hbU⟩ | hunsafe
    · exact hbU (mem_actualProfile.mpr ⟨hbT,hB⟩)
    · exact hunsafe (actual_selected_safe hG (fun t ht => (mem_actualProfile.mp ht).2) hB)
  have hfail : ¬ ∀ c < b, Active true B c → Nat.Coprime (n-b) (n-c) :=
    fun h => hnot ((hG b).mpr ⟨hbp,hbn,h⟩)
  push Not at hfail
  obtain ⟨c,hcb,hactive,hconflict⟩ := hfail
  have hBc : B c := by
    rcases hactive with h | ⟨_,hz⟩
    · exact h
    · exact False.elim (hconflict (by simpa [hz] using hanchor))
  have hcT : c ∉ T := by
    intro hct
    exact hunpaid ⟨c,mem_actualProfile.mpr ⟨hct,hBc⟩,hcb,hconflict⟩
  exact ⟨c,hBc,((hG c).mp hBc).1,hcb,hcT,actual_anchor hG hBc,
    actual_selected_safe hG (fun t ht => (mem_actualProfile.mp ht).2) hBc,hconflict⟩

/-- Common finite accounting lemma, also used when refining an inventory.
The payer set can be an actual history OR a hypothesized accepted set. -/
private theorem covered_credits_le_mass {n : ℕ} {T U Q V : Finset ℕ}
    {w : ℕ → ℚ} (hnon : ∀ b ∈ Q, 0 ≤ w b)
    (hcover : ∀ b ∈ Q, ∃ c ∈ V, ProfileSupport n T U b c)
    (hcap : ∀ c ∈ V, (∑ b ∈ Q,
      if ProfileSupport n T U b c then w b else 0) ≤ (1:ℚ)/c) :
    (∑ b ∈ Q, w b) ≤ profileMass V := by
  classical
  have hrow : ∀ b ∈ Q, w b ≤ ∑ c ∈ V,
      if ProfileSupport n T U b c then w b else 0 := by
    intro b hb
    obtain ⟨c,hc,hs⟩ := hcover b hb
    calc
      w b = (if ProfileSupport n T U b c then w b else 0) := by rw [if_pos hs]
      _ ≤ _ := Finset.single_le_sum
        (f := fun d => if ProfileSupport n T U b d then w b else 0)
        (fun d _ => by split <;> first | exact hnon b hb | exact le_rfl) hc
  calc
    _ ≤ ∑ b ∈ Q, ∑ c ∈ V, if ProfileSupport n T U b c then w b else 0 :=
      Finset.sum_le_sum hrow
    _ = ∑ c ∈ V, ∑ b ∈ Q, if ProfileSupport n T U b c then w b else 0 :=
      Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum hcap

/-- Restricting debt rows and narrowing their arithmetic supports can
only reduce load, even when many debts share the same possible owner. -/
private theorem support_load_mono {n : ℕ} {T U T' U' Q Q' : Finset ℕ}
    {w : ℕ → ℚ} (c : ℕ) (hQ : Q' ⊆ Q)
    (hnon : ∀ b ∈ Q, 0 ≤ w b)
    (hs : ∀ b ∈ Q', ProfileSupport n T' U' b c → ProfileSupport n T U b c) :
    (∑ b ∈ Q', if ProfileSupport n T' U' b c then w b else 0) ≤
      ∑ b ∈ Q, if ProfileSupport n T U b c then w b else 0 := by
  classical
  calc
    _ ≤ ∑ b ∈ Q', if ProfileSupport n T U b c then w b else 0 := by
      apply Finset.sum_le_sum
      intro b hb
      by_cases h : ProfileSupport n T' U' b c
      · rw [if_pos h,if_pos (hs b hb h)]
      · rw [if_neg h]
        split <;> first | exact hnon b (hQ hb) | exact le_rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hQ (fun b hb _ => by
      split <;> first | exact hnon b hb | exact le_rfl)

theorem refined_joint_bound_prefix {n D : ℕ} {B : ℕ → Prop}
    {T Q : Finset ℕ} {w : ℕ → ℚ}
    (hG : Greedy true n B) (hT : T ⊆ eligibleInventory n D)
    (hC : RefinedCertificate n D T (actualProfile B T) Q w) :
    profileMass (actualProfile B T) + (∑ b ∈ Q, w b) ≤
      profileMass (prefixInventory n B D) := by
  classical
  let U := actualProfile B T
  let S := prefixInventory n B D
  let E := S \ T
  have hUS : U ⊆ S := by
    intro a ha
    obtain ⟨hat,haB⟩ := mem_actualProfile.mp ha
    have h := mem_eligibleInventory.mp (hT hat)
    exact mem_prefixInventory.mpr ⟨h.2.2.1,h.2.1,haB⟩
  have hUE : Disjoint U E := Finset.disjoint_left.mpr
    (fun _ ha he => (Finset.mem_sdiff.mp he).2 (mem_actualProfile.mp ha).1)
  have hparts : U ∪ E = S := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_union.mp ha with hu|he
      · exact hUS hu
      · exact (Finset.mem_sdiff.mp he).1
    · intro ha
      by_cases ht : a∈T
      · exact Finset.mem_union.mpr (Or.inl
          (mem_actualProfile.mpr ⟨ht,(mem_prefixInventory.mp ha).2.2⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨ha,ht⟩))
  have hcover : ∀ b∈Q, ∃ c∈E, ProfileSupport n T U b c := by
    intro b hb
    have hd := (hC.1 b hb).1
    obtain ⟨c,hBc,hs⟩ := refined_debt_paid hG hd
    have hcD : c ≤ D := by have := hd.1.2.2.1; have := hs.2.1; omega
    exact ⟨c,Finset.mem_sdiff.mpr
      ⟨mem_prefixInventory.mpr ⟨hcD,((hG c).mp hBc).2.1,hBc⟩,hs.2.2.1⟩,hs⟩
  have hcap : ∀ c∈E, (∑ b∈Q, if ProfileSupport n T U b c then w b else 0) ≤
      (1:ℚ)/c := by
    intro c hc
    obtain ⟨hcS,hcT⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨_,hcn,hBc⟩ := mem_prefixInventory.mp hcS
    exact hC.2 c ((hG c).mp hBc).1 hcn hcT
  have hsum := covered_credits_le_mass (fun b hb => (hC.1 b hb).2) hcover hcap
  calc
    _ ≤ profileMass U + profileMass E := add_le_add_right hsum _
    _ = profileMass (U ∪ E) := (Finset.sum_union hUE).symm
    _ = _ := by rw [hparts]

theorem refined_lower_bound_prefix {n D : ℕ} {B : ℕ → Prop}
    {T : Finset ℕ} {L : ℚ} (hG : Greedy true n B)
    (hT : T ⊆ eligibleInventory n D)
    (hL : RefinedLowerCertificate n D T L) :
    L ≤ profileMass (prefixInventory n B D) := by
  obtain ⟨Q,w,hC,hbound⟩ := hL (actualProfile B T)
    (fun _ ht => (mem_actualProfile.mp ht).1) (actual_profile_compatible hG T)
  exact hbound.trans (refined_joint_bound_prefix hG hT hC)

/-- Passing from the old independent target language to the new arbitrary
inventory language does not lose any certified threshold. -/
theorem old_profile_lifts {n D : ℕ} {T : Finset ℕ} {L : ℚ}
    (hT : CompatibleFamily n T) (hTD : ∀ t∈T, t ≤ D)
    (hL : ProfileLowerCertificate n T L) :
    RefinedLowerCertificate n D T L := by
  intro U hU _
  obtain ⟨Q,w,hC,hbound⟩ := hL U hU
  refine ⟨Q,w,⟨?_,hC.2⟩,hbound⟩
  intro b hb
  obtain ⟨hd,hw⟩ := hC.1 b hb
  refine ⟨?_,hw⟩
  rcases hd with ⟨hbT,hbU⟩|⟨hbp,hbn,hanchor,hfuture,hunsafe⟩
  · have h := hT b hbT
    refine ⟨⟨h.1,h.2.1,hTD b hbT,h.2.2.1⟩,Or.inl ⟨hbT,hbU⟩,?_⟩
    rintro ⟨c,hc,hcb,hbad⟩
    exact hbad (h.2.2.2 c (hU hc) (by omega))
  · have hbD := profile_debt_le_cutoff hU hTD
      (show ProfileDebt n T U b from Or.inr ⟨hbp,hbn,hanchor,hfuture,hunsafe⟩)
    refine ⟨⟨hbp,hbn,hbD,hanchor⟩,Or.inr hunsafe,?_⟩
    rintro ⟨c,hc,hcb,_⟩
    have := hfuture c (hU hc)
    omega

/-- Refine an inventory T to T'. In a compatible profile U' on T',
the old profile is U' intersect T. Retire exactly the old debts paid
by newly accepted targets V=U' minus T, and charge their old credits
against V's existing reciprocal mass. The remaining supports shrink.
No cost is lost. -/
theorem refine_certificate {n D : ℕ} {T T' U' Q : Finset ℕ} {w : ℕ → ℚ}
    (hTT : T ⊆ T') (hcompat : CompatibleFamily n U')
    (hC : RefinedCertificate n D T (U' ∩ T) Q w) :
    ∃ Q' : Finset ℕ, RefinedCertificate n D T' U' Q' w ∧
      profileMass (U' ∩ T) + (∑ b∈Q, w b) ≤
        profileMass U' + ∑ b∈Q', w b := by
  classical
  let U := U'∩T
  let V := U' \ T
  let Q' := Q.filter (fun b => ¬ ∃ c∈V, ProfileSupport n T U b c)
  let R := Q \ Q'
  have hQ' : Q' ⊆ Q := Finset.filter_subset _ _
  have hnon : ∀ b∈Q, 0≤w b := fun b hb => (hC.1 b hb).2
  have hpartU : U∪V=U' := by
    ext a
    simp [U,V]
    tauto
  have hdisU : Disjoint U V := Finset.disjoint_left.mpr
    (fun _ hu hv => (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp hu).2)
  have hpartQ : Q'∪R=Q := by
    ext a
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h|h
      · exact hQ' h
      · exact (Finset.mem_sdiff.mp h).1
    · intro h
      by_cases hq : a∈Q'
      · exact Finset.mem_union.mpr (Or.inl hq)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨h,hq⟩))
  have hdisQ : Disjoint Q' R := Finset.disjoint_left.mpr
    (fun _ hq hr => (Finset.mem_sdiff.mp hr).2 hq)
  have hretire : ∀ b∈R, ∃ c∈V, ProfileSupport n T U b c := by
    intro b hb
    obtain ⟨hq,hnot⟩ := Finset.mem_sdiff.mp hb
    by_contra hno
    exact hnot (Finset.mem_filter.mpr ⟨hq,hno⟩)
  have hVcap : ∀ c∈V, (∑ b∈R, if ProfileSupport n T U b c then w b else 0) ≤
      (1:ℚ)/c := by
    intro c hc
    obtain ⟨hcU,hcT⟩ := Finset.mem_sdiff.mp hc
    have hd := hcompat c hcU
    exact (support_load_mono c (Finset.sdiff_subset : R ⊆ Q) hnon
      (fun _ _ h => h)).trans (hC.2 c hd.1 hd.2.1 hcT)
  have hpaid := covered_credits_le_mass
    (fun b hb => hnon b (Finset.mem_sdiff.mp hb).1) hretire hVcap
  have hC' : RefinedCertificate n D T' U' Q' w := by
    refine ⟨?_,?_⟩
    · intro b hb
      obtain ⟨hbQ,hno⟩ := Finset.mem_filter.mp hb
      obtain ⟨⟨hel,hforbid,hunpaid⟩,hw⟩ := hC.1 b hbQ
      refine ⟨⟨hel,?_,?_⟩,hw⟩
      · rcases hforbid with ⟨hbt,hbu⟩|hunsafe
        · exact Or.inl ⟨hTT hbt,fun h => hbu (Finset.mem_inter.mpr ⟨h,hbt⟩)⟩
        · exact Or.inr (fun hs => hunsafe (fun t ht hne =>
            hs t (Finset.mem_inter.mp ht).1 hne))
      · rintro ⟨c,hc,hcb,hbad⟩
        by_cases hct : c∈T
        · exact hunpaid ⟨c,Finset.mem_inter.mpr ⟨hc,hct⟩,hcb,hbad⟩
        · have hd := hcompat c hc
          have hcV : c∈V := Finset.mem_sdiff.mpr ⟨hc,hct⟩
          exact hno ⟨c,hcV,hd.1,hcb,hct,hd.2.2.1,
            (fun t ht hne => hd.2.2.2 t (Finset.mem_inter.mp ht).1 hne),hbad⟩
    · intro c hcp hcn hcT'
      have hcT : c∉T := fun h => hcT' (hTT h)
      apply (support_load_mono c hQ' hnon ?_).trans (hC.2 c hcp hcn hcT)
      intro b _ h
      exact ⟨h.1,h.2.1,hcT,h.2.2.2.1,
        (fun t ht hne => h.2.2.2.2.1 t (Finset.mem_inter.mp ht).1 hne),
        h.2.2.2.2.2⟩
  have hsumU : profileMass U + profileMass V=profileMass U' := by
    rw [← show profileMass (U∪V)=profileMass U+profileMass V from Finset.sum_union hdisU,
      hpartU]
  have hsumQ : (∑ b∈Q', w b)+(∑ b∈R,w b)=∑ b∈Q,w b := by
    rw [← Finset.sum_union hdisQ,hpartQ]
  refine ⟨Q',hC',?_⟩
  change profileMass U + (∑ b∈Q,w b) ≤ profileMass U' + ∑ b∈Q',w b
  linarith

theorem refined_lower_mono {n D : ℕ} {T T' : Finset ℕ} {L : ℚ}
    (hTT : T ⊆ T') (hL : RefinedLowerCertificate n D T L) :
    RefinedLowerCertificate n D T' L := by
  intro U' _ hcompat
  have hUcompat : CompatibleFamily n (U'∩T) := by
    intro a ha
    have h := hcompat a (Finset.mem_inter.mp ha).1
    exact ⟨h.1,h.2.1,h.2.2.1,fun t ht hne =>
      h.2.2.2 t (Finset.mem_inter.mp ht).1 hne⟩
  obtain ⟨Q,w,hC,hbound⟩ := hL (U'∩T) (fun _ ha => (Finset.mem_inter.mp ha).2) hUcompat
  obtain ⟨Q',hC',hbound'⟩ := refine_certificate hTT hcompat hC
  exact ⟨Q',w,hC',hbound.trans hbound'⟩

/-- If a profile on the FULL eligible prefix pays every omitted target
internally, it is exactly the actual prefix. This is reverse induction
on chronological decisions, not mere maximal independent packing. -/
theorem full_paid_profile_exact {n D : ℕ} {B : ℕ → Prop} {U : Finset ℕ}
    (hG : Greedy true n B) (hU : U ⊆ eligibleInventory n D)
    (hcompat : CompatibleFamily n U)
    (hpaid : ∀ b∈eligibleInventory n D, b∉U → EarlierPaid n U b) :
    U = prefixInventory n B D := by
  have hbits : ∀ a, a≤D → (B a ↔ a∈U) := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro haD
      constructor
      · intro hBa
        by_contra hnot
        have h := (hG a).mp hBa
        have he : a∈eligibleInventory n D := mem_eligibleInventory.mpr
          ⟨h.1,h.2.1,haD,actual_anchor hG hBa⟩
        obtain ⟨c,hc,hcb,hbad⟩ := hpaid a he hnot
        have hBc := (ih c hcb (by omega)).mpr hc
        exact hbad (h.2.2 c hcb (Or.inl hBc))
      · intro hUa
        have h := hcompat a hUa
        refine (hG a).mpr ⟨h.1,h.2.1,?_⟩
        intro c hca hactive
        rcases hactive with hBc|⟨_,hz⟩
        · exact h.2.2.2 c ((ih c hca (by omega)).mp hBc) (by omega)
        · simpa [hz] using h.2.2.1
  ext a
  constructor
  · intro ha
    have he := mem_eligibleInventory.mp (hU ha)
    exact mem_prefixInventory.mpr ⟨he.2.2.1,he.2.1,(hbits a he.2.2.1).mpr ha⟩
  · intro ha
    obtain ⟨hD,_,hB⟩ := mem_prefixInventory.mp ha
    exact (hbits a hD).mp hB

theorem full_inventory_support_empty {n D b c : ℕ} {U : Finset ℕ}
    (hb : PrefixEligible n D b) :
    ¬ ProfileSupport n (eligibleInventory n D) U b c := by
  intro hs
  exact hs.2.2.1 (mem_eligibleInventory.mpr
    ⟨hs.1,by have := hs.2.1; have := hb.2.1; omega,
     by have := hs.2.1; have := hb.2.2.1; omega,hs.2.2.2.1⟩)

/-- A wrong complete profile has a concrete unpayable target debt.
The absence of support is certified from the FULL eligible inventory. -/
theorem wrong_full_profile_empty_debt {n D : ℕ} {B : ℕ → Prop} {U : Finset ℕ}
    (hG : Greedy true n B) (hU : U ⊆ eligibleInventory n D)
    (hcompat : CompatibleFamily n U)
    (hne : U ≠ prefixInventory n B D) :
    ∃ b, RefinedDebt n D (eligibleInventory n D) U b ∧
      ∀ c, ¬ ProfileSupport n (eligibleInventory n D) U b c := by
  have hbad : ¬ ∀ b∈eligibleInventory n D, b∉U → EarlierPaid n U b :=
    fun h => hne (full_paid_profile_exact hG hU hcompat h)
  push Not at hbad
  obtain ⟨b,hb,hbU,hunpaid⟩ := hbad
  have he := mem_eligibleInventory.mp hb
  exact ⟨b,⟨he,Or.inl ⟨hb,hbU⟩,hunpaid⟩,fun _ => full_inventory_support_empty he⟩

/-- Completeness at the terminal level of the hierarchy. Wrong profiles
are refuted by one empty-support debt; the correct profile pays exactly
its own weight. No unbounded LP optimization assumption is needed. -/
theorem full_inventory_complete {n D : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) :
    RefinedLowerCertificate n D (eligibleInventory n D)
      (profileMass (prefixInventory n B D)) := by
  classical
  intro U hU hcompat
  by_cases h : U = prefixInventory n B D
  · refine ⟨∅,fun _ => 0,⟨by simp,?_⟩,?_⟩
    · intro c _ _ _
      simp
    · simp [h]
  · obtain ⟨b,hd,hzero⟩ := wrong_full_profile_empty_debt hG hU hcompat h
    let L := profileMass (prefixInventory n B D)
    refine ⟨{b},fun _ => L,⟨?_,?_⟩,?_⟩
    · intro a ha
      have he := Finset.mem_singleton.mp ha
      subst a
      exact ⟨hd,profileMass_nonneg _⟩
    · intro c _ _ _
      simp [hzero c]
    · simp only [Finset.sum_singleton]
      have := profileMass_nonneg U
      linarith

theorem refined_full_exact {n D : ℕ} {B : ℕ → Prop} {L : ℚ}
    (hG : Greedy true n B) :
    RefinedLowerCertificate n D (eligibleInventory n D) L ↔
      L ≤ profileMass (prefixInventory n B D) := by
  constructor
  · exact refined_lower_bound_prefix hG (fun _ h => h)
  · intro hl U hU hcompat
    obtain ⟨Q,w,hC,hbound⟩ := full_inventory_complete hG U hU hcompat
    exact ⟨Q,w,hC,hl.trans hbound⟩

/-- Exact addition of the forced deep baseline remains valid for every
level of the refined hierarchy. -/
theorem refined_plus_deep {n D F : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (T R : Finset ℕ) (L : ℚ)
    (hT : T ⊆ eligibleInventory n D) (hL : RefinedLowerCertificate n D T L)
    (hF : 1 ≤ F)
    (hR : ∀ a∈R, D<a ∧ a<n ∧ ∀ p, p.Prime → p∣n-a → F*a<p) :
    L + profileMass R ≤ profileMass (selectedInventory n B) := by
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
  have hd : Disjoint P R := Finset.disjoint_left.mpr (by
    intro a ha hb
    have := (mem_prefixInventory.mp ha).1
    have := (hR a hb).1
    omega)
  calc
    _ ≤ profileMass P+profileMass R := add_le_add_left
      (refined_lower_bound_prefix hG hT hL) _
    _ = profileMass (P∪R) := (Finset.sum_union hd).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset hPsub hRsub) (fun _ _ _ => by positivity)

#print axioms mem_eligibleInventory
#print axioms profileMass_nonneg
#print axioms actual_anchor
#print axioms actual_profile_compatible
#print axioms refined_debt_paid
#print axioms refined_joint_bound_prefix
#print axioms refined_lower_bound_prefix
#print axioms old_profile_lifts
#print axioms refine_certificate
#print axioms refined_lower_mono
#print axioms full_paid_profile_exact
#print axioms full_inventory_support_empty
#print axioms wrong_full_profile_empty_debt
#print axioms full_inventory_complete
#print axioms refined_full_exact
#print axioms refined_plus_deep
/-- The two-target inventory {5,8} at n=11 is not compatible: its
translated marks 6 and 3 share a prime. The refined language still
certifies 1/2, with a separate debt in every admissible profile. -/
theorem conflicting_inventory_fixture :
    RefinedLowerCertificate 11 10 ({5,8} : Finset ℕ) (1/2 : ℚ) := by
  classical
  intro U hU hcompat
  have hboth : ¬ (5∈U ∧ 8∈U) := by
    rintro ⟨h5,h8⟩
    have h := (hcompat 5 h5).2.2.2 8 h8 (by decide)
    exact (by decide : ¬ Nat.Coprime (11-5) (11-8)) h
  have hcases : U=∅ ∨ U={5} ∨ U={8} := by
    by_cases h5 : 5∈U
    · right; left
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        have h := hU ha
        simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
        rcases h with h | h
        · exact h
        · subst a
          exact False.elim (hboth ⟨h5,ha⟩)
      · simpa using Finset.card_pos.mpr (show U.Nonempty from ⟨5,h5⟩)
    · by_cases h8 : 8∈U
      · right; right
        apply Finset.eq_of_subset_of_card_le
        · intro a ha
          have h := hU ha
          simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
          rcases h with h | h
          · subst a
            exact False.elim (h5 ha)
          · exact h
        · simpa using Finset.card_pos.mpr (show U.Nonempty from ⟨8,h8⟩)
      · left
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        have h := hU ha
        simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with h | h
        · subst a
          exact h5 ha
        · subst a
          exact h8 ha
  have one_debt (V : Finset ℕ) (b : ℕ)
      (hd : RefinedDebt 11 10 {5,8} V b)
      (hs : ∀ c, ProfileSupport 11 {5,8} V b c → c=2) :
      ∃ Q : Finset ℕ, ∃ w : ℕ → ℚ,
        RefinedCertificate 11 10 {5,8} V Q w ∧
          (1/2 : ℚ) ≤ profileMass V + ∑ a∈Q,w a := by
    refine ⟨{b},fun _ => (1/2:ℚ),⟨?_,?_⟩,?_⟩
    · intro a ha
      have he := Finset.mem_singleton.mp ha
      subst a
      exact ⟨hd,by norm_num⟩
    · intro c _ _ _
      simp only [Finset.sum_singleton]
      by_cases hc : ProfileSupport 11 {5,8} V b c
      · rw [if_pos hc,hs c hc]
        norm_num
      · rw [if_neg hc]
        positivity
    · simp only [Finset.sum_singleton]
      have := profileMass_nonneg V
      linarith
  rcases hcases with h|h|h <;> subst U
  · refine one_debt ∅ 8 ?_ ?_
    · refine ⟨by norm_num [PrefixEligible,Nat.Coprime],Or.inl ⟨by decide,by decide⟩,?_⟩
      simp [EarlierPaid]
    · intro c hs
      have hc1 := hs.1
      have hc2 := hs.2.1
      have hct := hs.2.2.1
      have hbad := hs.2.2.2.2.2
      interval_cases c <;> simp_all [Nat.Coprime]
  · refine one_debt {5} 1 ?_ ?_
    · refine ⟨by norm_num [PrefixEligible,Nat.Coprime],Or.inr ?_,?_⟩
      · intro hs
        exact (by decide : ¬ Nat.Coprime (11-1) (11-5)) (hs 5 (by decide) (by decide))
      · rintro ⟨c,hc,hlt,_⟩
        have : c=5 := Finset.mem_singleton.mp hc
        omega
    · intro c hs
      have := hs.1
      have := hs.2.1
      omega
  · refine one_debt {8} 2 ?_ ?_
    · refine ⟨by norm_num [PrefixEligible,Nat.Coprime],Or.inr ?_,?_⟩
      · intro hs
        exact (by decide : ¬ Nat.Coprime (11-2) (11-8)) (hs 8 (by decide) (by decide))
      · rintro ⟨c,hc,hlt,_⟩
        have : c=8 := Finset.mem_singleton.mp hc
        omega
    · intro c hs
      have hc1 := hs.1
      have hc2 := hs.2.1
      have hbad := hs.2.2.2.2.2
      interval_cases c ; simp_all [Nat.Coprime]

/-- In the old compatible-family language a singleton can be bounded
from above by inspecting only its empty accepted profile. -/
theorem old_singleton_ceiling {n b c : ℕ} {L : ℚ}
    (hL : ProfileLowerCertificate n ({b} : Finset ℕ) L)
    (hcp : 0<c) (hcn : c<n)
    (hs : ProfileSupport n {b} ∅ b c) : L ≤ (1:ℚ)/c := by
  classical
  obtain ⟨Q,w,hC,hbound⟩ := hL ∅ (Finset.empty_subset _)
  have hrow : ∀ a∈Q, a=b := by
    intro a ha
    rcases (hC.1 a ha).1 with ⟨hat,_⟩|⟨_,_,_,_,hbad⟩
    · exact Finset.mem_singleton.mp hat
    · exfalso
      exact hbad (by simp [TargetSafe])
  have hcap := hC.2 c hcp hcn hs.2.2.1
  have heq : (∑ a∈Q, if ProfileSupport n {b} ∅ a c then w a else 0)=
      ∑ a∈Q,w a := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [hrow a ha,if_pos hs]
  rw [heq] at hcap
  simp only [Finset.sum_empty,zero_add] at hbound
  exact hbound.trans hcap

theorem conflicting_inventory_old_ceiling_five {L : ℚ}
    (hL : ProfileLowerCertificate 11 ({5} : Finset ℕ) L) : L≤(1/3:ℚ) := by
  have h := old_singleton_ceiling hL (c:=3) (by decide) (by decide)
    (by norm_num [ProfileSupport,TargetSafe,Nat.Coprime])
  exact h

theorem conflicting_inventory_old_ceiling_eight {L : ℚ}
    (hL : ProfileLowerCertificate 11 ({8} : Finset ℕ) L) : L≤(1/5:ℚ) := by
  have h := old_singleton_ceiling hL (c:=5) (by decide) (by decide)
    (by norm_num [ProfileSupport,TargetSafe,Nat.Coprime])
  exact h

#print axioms conflicting_inventory_fixture
#print axioms old_singleton_ceiling
#print axioms conflicting_inventory_old_ceiling_five
#print axioms conflicting_inventory_old_ceiling_eight

end Erdos460.HalfRough
