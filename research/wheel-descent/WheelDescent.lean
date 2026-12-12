import ShiftTail

/-! Exact self-similarity under a positive wheel shift. All selection
predicates come from the merged definition-zero Acquisition model. -/
namespace Erdos460.Acquisition.WheelDescent
open ShiftTail

theorem shift_divisibility {M Y s a p : Nat}
    (hw : Wheel M Y) (hp : Prime p) (hpY : p≤Y) (ha : a≤s) :
    p ∣ M+s-a ↔ p ∣ s-a := by
  have he : M+s-a=M+(s-a) := by omega
  rw [he]
  constructor
  · intro hd
    have h := Nat.dvd_sub hd (hw p hp hpY)
    rwa [show M+(s-a)-M=s-a by omega] at h
  · exact Nat.dvd_add (hw p hp hpY)

theorem prefix_pair {M Y s a d : Nat}
    (hw : Wheel M Y) (hsY : s≤Y) (ha : a<d) (hd : d<s) :
    Nat.Coprime (M+s-d) (M+s-a) ↔ Nat.Coprime (s-d) (s-a) := by
  constructor
  · intro h
    apply (coprime_iff_no_common_prime (by omega : 0<s-d)).mpr
    intro p hp hpd hpa
    have hgap := gap_dvd ha hd hpa hpd
    have hle := Nat.le_of_dvd (by omega : 0<d-a) hgap
    exact (coprime_iff_no_common_prime (by omega : 0<M+s-d)).mp h p hp
      ((shift_divisibility hw hp (by omega) (by omega : d≤s)).mpr hpd)
      ((shift_divisibility hw hp (by omega) (by omega : a≤s)).mpr hpa)
  · intro h
    apply (coprime_iff_no_common_prime (by omega : 0<M+s-d)).mpr
    intro p hp hpd hpa
    have hgap := gap_dvd ha (by omega : d<M+s) hpa hpd
    have hle := Nat.le_of_dvd (by omega : 0<d-a) hgap
    exact (coprime_iff_no_common_prime (by omega : 0<s-d)).mp h p hp
      ((shift_divisibility hw hp (by omega) (by omega : d≤s)).mp hpd)
      ((shift_divisibility hw hp (by omega) (by omega : a≤s)).mp hpa)

/-- Every earlier bit, including the anchor, is the actual smaller scan. -/
theorem prefix_copy {M Y s : Nat} {S T : Nat → Prop}
    (hw : Wheel M Y) (hsY : s≤Y) (gS : Greedy (M+s) S) (gT : Greedy s T) :
    ∀ d, d<s → (S d ↔ T d) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    constructor
    · intro h
      apply (gT d).mpr
      refine ⟨hd,?_⟩
      intro a ha hTa
      apply (prefix_pair hw hsY ha hd).mp
      exact ((gS d).mp h).2 a ha ((ih a ha (by omega)).mpr hTa)
    · intro h
      apply (gS d).mpr
      refine ⟨by omega,?_⟩
      intro a ha hSa
      apply (prefix_pair hw hsY ha hd).mpr
      exact ((gT d).mp h).2 a ha ((ih a ha (by omega)).mp hSa)

/-- The next offset s+1 is forced: any shared prime would divide M-1
and be at most s+1, hence divide M. -/
theorem after_center {M Y s : Nat} {S : Nat → Prop}
    (hw : Wheel M Y) (hM : Y<M) (hs : s+1≤Y)
    (gS : Greedy (M+s) S) : S (s+1) := by
  apply (gS _).mpr
  refine ⟨by omega,?_⟩
  intro a ha hSa
  apply (coprime_iff_no_common_prime (by omega : 0<M+s-(s+1))).mpr
  intro q hq hqd hqa
  have hg := gap_dvd ha (by omega : s+1<M+s) hqa hqd
  have hle := Nat.le_of_dvd (by omega : 0<s+1-a) hg
  have hqM := hw q hq (by omega)
  have hh := Nat.dvd_sub hqM hqd
  rw [show M-(M+s-(s+1))=1 by omega] at hh
  have hh1 := Nat.dvd_one.mp hh
  have := hq.1
  omega

/-- Every prime <= s is already acquired in the copied prefix, so a
later mark divisible by it cannot be selected. -/
theorem small_prime_blocked {M Y s d p : Nat} {S T : Nat → Prop}
    (hw : Wheel M Y) (hsY : s≤Y) (gS : Greedy (M+s) S)
    (gT : Greedy s T) (hp : Prime p) (hps : p≤s) (hd : s≤d)
    (hpd : p∣M+s-d) : ¬S d := by
  intro hSd
  let tau := owner s T
  have hsch : Schedule s tau := greedy_to_schedule gT
  have htime := prime_deadline hsch hp hps
  have hlt : tau p<s := by have := hp.1; omega
  have hown := (owner_spec gT hp hlt).mp (show owner s T p=tau p from rfl)
  have ha := (prefix_copy hw hsY gS gT _ hlt).mpr hown.1
  have hpa := (shift_divisibility hw hp (by omega) (by omega : tau p≤s)).mpr hown.2
  exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpa
    (greedy_pairwise gS hSd ha (by omega))

/-- Exact classification of the entire positive-shift prefix,
including the previously unclassified transient s<d<=2s. -/
theorem positive_wheel_prefix {M Y s d : Nat} {S T : Nat → Prop}
    (hw : Wheel M Y) (hM : Y<M) (hs : 2≤s) (hsY : s≤Y) (hdY : d≤Y)
    (gS : Greedy (M+s) S) (gT : Greedy s T) :
    S d ↔ (d<s ∧ T d) ∨ d=s+1 ∨ (2*s<d ∧ Prime (d-s)) := by
  by_cases hds : d<s
  · have he := prefix_copy hw hsY gS gT d hds
    simpa [hds,show d≠s+1 by omega,show ¬2*s<d by omega] using he
  by_cases hcenter : d=s
  · subst d
    have hn := shift_center_rejected hw hs hsY hM gS
    simp [hn,show ¬2*s<s by omega]
  by_cases hnext : d=s+1
  · subst d
    have hp := after_center hw hM hdY gS
    simp [hp]
  have hds' : s+2≤d := by omega
  constructor
  · intro hSd
    obtain ⟨p,hp,hpd⟩ := prime_factor (by omega : 1<d-s)
    have hple := Nat.le_of_dvd (by omega : 0<d-s) hpd
    have hpm : p∣M+s-d := by
      rw [show M+s-d=M-(d-s) by omega]
      exact Nat.dvd_sub (hw p hp (by omega)) hpd
    by_cases hps : p≤s
    · exact False.elim (small_prime_blocked hw hsY gS gT hp hps (by omega) hpm hSd)
    · have hsp : s<p := by omega
      have hSp := positive_prime_forced hw hM hs hsp hp (by omega) gS
      have hpp : p∣M+s-(s+p) := by
        rw [show M+s-(s+p)=M-p by omega]
        exact Nat.dvd_sub (hw p hp (by omega)) (Nat.dvd_refl p)
      have he := unique_owner gS hp hSd hSp hpm hpp
      refine Or.inr (Or.inr ⟨by omega,?_⟩)
      rwa [show d-s=p by omega]
  · rintro (⟨h,_⟩ | h | ⟨h,hp⟩)
    · omega
    · omega
    · have h := positive_prime_forced hw hM hs (by omega : s<d-s) hp
        (by omega : s+(d-s)≤Y) gS
      rwa [show s+(d-s)=d by omega] at h

noncomputable def prefixSupport (Y : Nat) (S : Nat → Prop) : List Nat :=
  open Classical in
  (List.range (Y+1)).filter fun d => decide (0<d ∧ S d)

noncomputable def wheelTail (s Y : Nat) : List Nat :=
  open Classical in
  ((List.range (Y+1-s)).map (fun i => s+i)).filter
    fun d => decide (d=s+1 ∨ (2*s<d ∧ Prime (d-s)))

/-- Exact list identity, not only an inequality or cardinality:
the two supports are disjoint, preserve order and count each offset once. -/
theorem prefix_support_eq {M Y s : Nat} {S T : Nat → Prop}
    (hw : Wheel M Y) (hM : Y<M) (hs : 2≤s) (hsY : s≤Y)
    (gS : Greedy (M+s) S) (gT : Greedy s T) :
    prefixSupport Y S = greedySupport s T ++ wheelTail s Y := by
  classical
  unfold prefixSupport greedySupport wheelTail
  rw [show List.range (Y+1) = List.range s ++
       (List.range (Y+1-s)).map (fun i => s+i) by
         rw [← List.range_add,show s+(Y+1-s)=Y+1 by omega]]
  rw [List.filter_append]
  congr 1
  · apply List.filter_congr
    intro d hd
    have hlt := List.mem_range.mp hd
    simp [prefix_copy hw hsY gS gT d hlt]
  · apply List.filter_congr
    intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    have hlt := List.mem_range.mp hi
    have hY : s+i≤Y := by omega
    have h := positive_wheel_prefix hw hM hs hsY hY gS gT
    have hn : ¬s+i<s := by omega
    have hp : 0<s+i := by omega
    simp [h,hn,hp]

theorem harmonic_append (xs ys : List Nat) :
    harmonic (xs++ys) = harmonic xs+harmonic ys := by
  unfold harmonic
  rw [List.map_append,List.sum_append]

theorem reciprocal_nonneg (a : Nat) : (0 : Rat) ≤ 1 / Rat.ofInt (Int.ofNat a) := by
  change (0 : Rat) ≤ ((1 : Int) : Rat) / ((Int.ofNat a : Int) : Rat)
  rw [← Rat.divInt_eq_div]
  exact Rat.divInt_nonneg (by decide) (Int.natCast_nonneg a)

theorem harmonic_nonneg (xs : List Nat) : (0 : Rat) ≤ harmonic xs := by
  induction xs with
  | nil => decide
  | cons a as ih =>
    simp only [harmonic,List.map_cons,List.sum_cons] at ih ⊢
    exact Rat.add_nonneg (reciprocal_nonneg a) ih

theorem harmonic_sublist {xs ys : List Nat} (h : xs.Sublist ys) :
    harmonic xs ≤ harmonic ys := by
  induction h with
  | slnil => exact Rat.le_refl
  | cons a h ih =>
    change harmonic _ ≤ 1 / Rat.ofInt (Int.ofNat a) + harmonic _
    apply Rat.le_trans ih
    simpa only [Rat.zero_add] using
      (Rat.add_le_add_right (c := harmonic _) ).mpr (reciprocal_nonneg a)
  | cons_cons a h ih =>
    change 1 / Rat.ofInt (Int.ofNat a) + harmonic _ ≤
      1 / Rat.ofInt (Int.ofNat a) + harmonic _
    exact Rat.add_le_add_left.mpr ih

/-- Full cost retains the full smaller-endpoint cost plus the tail.
This is the reusable descent inequality at the exact rational weights. -/
theorem wheel_cost_descent {M Y s : Nat} {S T : Nat → Prop}
    (hw : Wheel M Y) (hM : Y<M) (hs : 2≤s) (hsY : s≤Y)
    (gS : Greedy (M+s) S) (gT : Greedy s T) :
    greedyCost s T + harmonic (wheelTail s Y) ≤ greedyCost (M+s) S := by
  have hsub : (prefixSupport Y S).Sublist (greedySupport (M+s) S) := by
    classical
    unfold prefixSupport greedySupport
    exact List.Sublist.filter _ (List.range_sublist.mpr (by omega))
  have h := harmonic_sublist hsub
  rw [prefix_support_eq hw hM hs hsY gS gT,harmonic_append] at h
  exact h

/-! The cofinal hard-endpoint reduction. Only the two prime-tail
estimates are analytic inputs. The induction of thresholds is exact. -/

noncomputable def cost (n : Nat) : Rat := greedyCost n (selected n)

theorem cost_nonneg (n : Nat) : (0 : Rat) ≤ cost n :=
  harmonic_nonneg _

def shallow (Y0 n : Nat) : Prop :=
  ∃ M Y s, n=M+s ∧ Y0≤Y ∧ Y<M ∧ Wheel M Y ∧ 2≤s ∧ s*s≤Y

def hard (Y0 n : Nat) : Prop := ¬ shallow Y0 n

def level (k : Nat) : Rat := (k : Rat) * (1/4)

theorem level_succ (k : Nat) : level (k+1) = level k + 1/4 := by
  unfold level
  rw [Rat.natCast_add,Rat.add_mul]
  have h : ((1 : Nat) : Rat) * (1/4) = 1/4 := by decide +kernel
  rw [h]

theorem level_le_cast (k : Nat) : level k ≤ (k : Rat) := by
  unfold level
  have h := Rat.mul_le_mul_of_nonneg_left (by decide +kernel : (1/4 : Rat)≤1)
    (Rat.natCast_nonneg (a := k))
  simpa only [Rat.mul_one] using h

theorem level_four (k : Nat) : level (k*4) = (k : Rat) := by
  unfold level
  rw [Rat.natCast_mul,Rat.mul_assoc]
  have h : ((4 : Nat) : Rat) * (1/4) = 1 := by decide +kernel
  rw [h,Rat.mul_one]

def HardDivergence (Y0 : Nat) : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N≤n → hard Y0 n →
    (C : Rat) ≤ cost n

/-- Uniform positive gain on the growing shallow-residue regime. -/
def TailFloor : Prop :=
  ∃ Y0, ∀ s Y, 2≤s → s*s≤Y → Y0≤Y →
    (1/4 : Rat) ≤ harmonic (wheelTail s Y)

/-- Fixed finite residues have divergent shifted-prime tails. -/
def BoundedTail : Prop :=
  ∀ B k : Nat, ∃ Y0, ∀ s Y, 2≤s → s<B → s*s≤Y → Y0≤Y →
    level k ≤ harmonic (wheelTail s Y)

theorem add_bound {a b c d : Rat} (h : a≤b) (h' : c≤d) :
    a+c≤b+d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr h')

theorem shallow_cost_descent {M Y s : Nat} (hw : Wheel M Y)
    (hM : Y<M) (hs : 2≤s) (hsy : s*s≤Y) :
    cost s+harmonic (wheelTail s Y)≤cost (M+s) := by
  have hle := Nat.le_mul_of_pos_right s (by omega : 0<s)
  exact wheel_cost_descent hw hM hs (by omega)
    (selected_greedy _) (selected_greedy _)

/-- Exact conditional reduction to the hard class. The two displayed
tail inputs are isolated, not assumed as axioms. -/
theorem divergence_iff_hard (hf : TailFloor) (hb : BoundedTail) :
    GreedyDivergence ↔ ∀ Y0, HardDivergence Y0 := by
  constructor
  · intro h Y0 C
    obtain ⟨N,hN⟩ := h C
    refine ⟨N,?_⟩
    intro n hn _
    have he := hN n hn _ (selected_greedy n)
    exact he
  · intro hh
    have hlevel : ∀ k : Nat, ∃ N, ∀ n, N≤n → level k≤cost n := by
      intro k
      induction k with
      | zero =>
        refine ⟨0,?_⟩
        intro n _
        have hz : level 0 = 0 := by decide +kernel
        rw [hz]
        exact cost_nonneg n
      | succ k ih =>
        obtain ⟨N,hN⟩ := ih
        obtain ⟨Y1,hY1⟩ := hf
        obtain ⟨Y2,hY2⟩ := hb N (k+1)
        let Y0 := max Y1 Y2
        obtain ⟨N',hN'⟩ := hh Y0 (k+1)
        refine ⟨N',?_⟩
        intro n hn
        classical
        by_cases hhard : hard Y0 n
        · exact Rat.le_trans (level_le_cast _) (hN' n hn hhard)
        · have hsh : shallow Y0 n := Classical.byContradiction hhard
          obtain ⟨M,Y,s,hn',hy,hM,hw,hs,hsy⟩ := hsh
          have hdesc := shallow_cost_descent hw hM hs hsy
          rw [← hn'] at hdesc
          by_cases hsN : N≤s
          · rw [level_succ]
            exact Rat.le_trans
              (add_bound (hN s hsN) (hY1 s Y hs hsy (by dsimp [Y0] at hy; omega)))
              hdesc
          · have htail := hY2 s Y hs (by omega) hsy
              (by dsimp [Y0] at hy; omega)
            have hcost := add_bound (cost_nonneg s) htail
            rw [Rat.zero_add] at hcost
            exact Rat.le_trans hcost hdesc
    intro C
    obtain ⟨N,hN⟩ := hlevel (C*4)
    refine ⟨N,?_⟩
    intro n hn S gS
    have h := hN n hn
    rw [level_four] at h
    have he := greedy_unique gS (selected_greedy n)
    rw [he]
    exact h

def HardBounded : Prop :=
  ∃ Y0 C : Nat, ∀ N : Nat, ∃ n, N≤n ∧ hard Y0 n ∧ ¬ (C : Rat)≤cost n

/-- A bounded sequence can be chosen entirely in one hard class.
No change of endpoint convention or auxiliary sequence is used. -/
theorem bounded_iff_hard_bounded (hf : TailFloor) (hb : BoundedTail) :
    (¬ GreedyDivergence) ↔ HardBounded := by
  rw [divergence_iff_hard hf hb]
  classical
  constructor
  · intro h
    by_cases he : HardBounded
    · exact he
    · exfalso
      apply h
      intro Y0 C
      by_cases hg : ∃ N, ∀ n, N≤n → hard Y0 n → (C : Rat)≤cost n
      · exact hg
      · exfalso
        apply he
        refine ⟨Y0,C,?_⟩
        intro N
        by_cases hbad : ∃ n, N≤n ∧ hard Y0 n ∧ ¬ (C : Rat)≤cost n
        · exact hbad
        · exfalso
          apply hg
          exact ⟨N,fun n hn hh => Classical.byContradiction
            (fun hc => hbad ⟨n,hn,hh,hc⟩)⟩
  · rintro ⟨Y0,C,h⟩ hg
    obtain ⟨N,hN⟩ := hg Y0 C
    obtain ⟨n,hn,hh,hbad⟩ := h N
    exact hbad (hN n hn hh)

#print axioms bounded_iff_hard_bounded

#print axioms divergence_iff_hard

#print axioms shift_divisibility
#print axioms prefix_pair
#print axioms prefix_copy
#print axioms after_center
#print axioms small_prime_blocked
#print axioms positive_wheel_prefix
#print axioms prefix_support_eq
#print axioms harmonic_sublist
#print axioms wheel_cost_descent
end Erdos460.Acquisition.WheelDescent
