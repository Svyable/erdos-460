import AcquisitionFixedPoint

namespace Erdos460.CausalPeeling
open Erdos460.Acquisition

def Candidate (n d : Nat) : Prop :=
  0 < d ∧ d < n ∧ Nat.Coprime (n-d) n

def Pos (S : Nat → Prop) (d : Nat) : Prop := 0<d ∧ S d

def Included (A B : Nat → Prop) : Prop := ∀ d, A d → B d

def Step (n : Nat) (T : Nat → Prop) (d : Nat) : Prop :=
  Candidate n d ∧ ∀ a, 0<a → a<d → T a → Nat.Coprime (n-d) (n-a)

theorem step_antitone {n : Nat} {A B : Nat → Prop} (h : Included A B) :
    Included (Step n B) (Step n A) := by
  intro d hd
  exact ⟨hd.1,fun a ha had hA => hd.2 a ha had (h a hA)⟩

theorem step_fixed {n : Nat} {S : Nat → Prop} (hg : Greedy n S) (d : Nat) :
    Step n (Pos S) d ↔ Pos S d := by
  constructor
  · intro h
    refine ⟨h.1.1,(hg d).mpr ⟨h.1.2.1,?_⟩⟩
    intro a had hsa
    by_cases ha : a=0
    · simpa [ha] using h.1.2.2
    · exact h.2 a (by omega) had ⟨by omega,hsa⟩
  · intro h
    have hh := (hg d).mp h.2
    have hz := greedy_zero hg (by have := h.1; have := hh.1; omega)
    exact ⟨⟨h.1,hh.1,by simpa using hh.2 0 h.1 hz⟩,
      fun a _ had hsa => hh.2 a had hsa.2⟩

/-- Two-sided, monotone parallel peeling of the positive-offset DAG.
The anchor is accounted for exactly in Candidate. -/
def bounds (n : Nat) : Nat → (Nat → Prop) × (Nat → Prop)
  | 0 => (fun _ => False,Candidate n)
  | k+1 =>
    let L := Step n (bounds n k).2
    (L,Step n L)

def lower (n k : Nat) : Nat → Prop := (bounds n k).1
def upper (n k : Nat) : Nat → Prop := (bounds n k).2

theorem lower_succ (n k d : Nat) :
    lower n (k+1) d ↔ Step n (upper n k) d := Iff.rfl

theorem upper_succ (n k d : Nat) :
    upper n (k+1) d ↔ Step n (lower n (k+1)) d := Iff.rfl

theorem bracket {n : Nat} {S : Nat → Prop} (hg : Greedy n S) (k : Nat) :
    Included (lower n k) (Pos S) ∧ Included (Pos S) (upper n k) := by
  induction k with
  | zero =>
    refine ⟨fun _ h => False.elim h,?_⟩
    intro d hd
    exact ((step_fixed hg d).mpr hd).1
  | succ k ih =>
    have hL : Included (lower n (k+1)) (Pos S) := by
      intro d hd
      exact (step_fixed hg d).mp (step_antitone ih.2 d hd)
    refine ⟨hL,?_⟩
    intro d hd
    exact step_antitone hL d ((step_fixed hg d).mpr hd)

theorem monotone_round (n k : Nat) :
    Included (lower n k) (lower n (k+1)) ∧
      Included (upper n (k+1)) (upper n k) := by
  induction k with
  | zero =>
    exact ⟨fun _ h => False.elim h,fun _ h => h.1⟩
  | succ k ih =>
    have hL : Included (lower n (k+1)) (lower n (k+1+1)) :=
      step_antitone ih.2
    exact ⟨hL,step_antitone hL⟩

def Unknown (n k d : Nat) : Prop := upper n k d ∧ ¬lower n k d

theorem unknown_candidate {n k d : Nat} (h : Unknown n k d) :
    Candidate n d := by
  cases k with
  | zero => exact h.1
  | succ k => exact ((upper_succ n k d).mp h.1).1

/-- If a decision is unresolved after a round, there is an earlier
unresolved collision with the OPPOSITE actual greedy bit.
This is not merely a path in an arbitrary collision graph. -/
theorem unresolved_predecessor {n k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hu : Unknown n (k+1) d) :
    ∃ a, 0<a ∧ a<d ∧ Unknown n k a ∧
      (S a ↔ ¬S d) ∧ ¬Nat.Coprime (n-d) (n-a) := by
  have hd := unknown_candidate hu
  have hupper := (upper_succ n k d).mp hu.1
  by_cases hs : S d
  · have hbad : ∃ a, 0<a ∧ a<d ∧ upper n k a ∧
        ¬Nat.Coprime (n-d) (n-a) := by
      by_cases he : ∃ a, 0<a ∧ a<d ∧ upper n k a ∧
          ¬Nat.Coprime (n-d) (n-a)
      · exact he
      · exfalso
        apply hu.2
        refine ⟨hd,?_⟩
        intro a ha had hU
        by_cases hc : Nat.Coprime (n-d) (n-a)
        · exact hc
        · exact False.elim (he ⟨a,ha,had,hU,hc⟩)
    obtain ⟨a,ha,had,hU,hc⟩ := hbad
    have hn : ¬S a := fun h => hc (((hg d).mp hs).2 a had h)
    refine ⟨a,ha,had,⟨hU,?_⟩,?_ ,hc⟩
    · intro h
      exact hn ((bracket hg k).1 a h).2
    · exact ⟨fun h => False.elim (hn h),fun h => False.elim (h hs)⟩
  · have hbad : ∃ a, 0<a ∧ a<d ∧ S a ∧ ¬Nat.Coprime (n-d) (n-a) := by
      by_cases he : ∃ a, 0<a ∧ a<d ∧ S a ∧ ¬Nat.Coprime (n-d) (n-a)
      · exact he
      · exfalso
        apply hs
        apply (hg d).mpr
        refine ⟨hd.2.1,?_⟩
        intro a had hsa
        by_cases ha : a=0
        · simpa [ha] using hd.2.2
        · by_cases hc : Nat.Coprime (n-d) (n-a)
          · exact hc
          · exact False.elim (he ⟨a,by omega,had,hsa,hc⟩)
    obtain ⟨a,ha,had,hsa,hc⟩ := hbad
    refine ⟨a,ha,had,⟨(bracket hg k).2 a ⟨ha,hsa⟩,?_⟩,?_ ,hc⟩
    · intro hL
      exact hc (hupper.2 a ha had ((monotone_round n k).1 a hL))
    · exact ⟨fun _ => hs,fun _ => hsa⟩

/-- Wheel separation for an actual unresolved collision, including
parity. No assumption about any distribution of prime residues. -/
theorem collision_gap {n a d q : Nat} (hn : 2∣n)
    (hw : ∀ p, Prime p → p<q → p∣n)
    (ha : Candidate n a) (hd : Candidate n d) (had : a<d)
    (hc : ¬Nat.Coprime (n-d) (n-a)) :
    ∃ p, Prime p ∧ q≤p ∧ p∣n-d ∧ p∣n-a ∧ 2*p≤d-a := by
  have hex : ∃ p, Prime p ∧ p∣n-d ∧ p∣n-a := by
    by_cases h : ∃ p, Prime p ∧ p∣n-d ∧ p∣n-a
    · exact h
    · exfalso
      apply hc
      apply (coprime_iff_no_common_prime (by have := hd.2.1; omega : 0<n-d)).mpr
      intro p hp hpd hpa
      exact h ⟨p,hp,hpd,hpa⟩
  obtain ⟨p,hp,hpd,hpa⟩ := hex
  have hpn : ¬p∣n := fun h => Nat.not_coprime_of_dvd_of_dvd hp.1 hpd h hd.2.2
  have hpq : q≤p := by
    by_cases h : p<q
    · exact False.elim (hpn (hw p hp h))
    · omega
  have hgap := Nat.dvd_sub hpa hpd
  rw [show n-a-(n-d)=d-a by have := hd.2.1; omega] at hgap
  have h2d : ¬2∣n-d := fun h => Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) h hn hd.2.2
  have h2a : ¬2∣n-a := fun h => Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) h hn ha.2.2
  have hodd_d : (n-d)%2=1 := by
    by_cases h : (n-d)%2=0
    · exact False.elim (h2d (Nat.dvd_of_mod_eq_zero h))
    · omega
  have hodd_a : (n-a)%2=1 := by
    by_cases h : (n-a)%2=0
    · exact False.elim (h2a (Nat.dvd_of_mod_eq_zero h))
    · omega
  have hpodd : p%2=1 := by
    by_cases h : p%2=0
    · exact False.elim (h2d (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) hpd))
    · omega
  obtain ⟨j,hj⟩ := hgap
  have hj2 : 2≤j := by
    by_cases h : j=0
    · simp [h] at hj
      omega
    · by_cases h' : j=1
      · simp [h'] at hj
        omega
      · omega
  refine ⟨p,hp,hpq,hpd,hpa,?_⟩
  rw [hj,Nat.mul_comm 2 p]
  exact Nat.mul_le_mul_left p hj2

/-- Every unresolved round has to spend one real wheel gap.
With a large wheel, the certified minorant is exact on a
correspondingly larger prefix after the same number of rounds. -/
theorem unresolved_depth {n q k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hn : 2∣n)
    (hw : ∀ p, Prime p → p<q → p∣n)
    (hu : Unknown n k d) : 1+2*q*k≤d := by
  induction k generalizing d with
  | zero =>
    have hh := (unknown_candidate hu).1
    omega
  | succ k ih =>
    obtain ⟨a,_,had,hua,_,hc⟩ := unresolved_predecessor hg hu
    obtain ⟨p,_,hpq,_,_,hp⟩ :=
      collision_gap hn hw (unknown_candidate hua) (unknown_candidate hu) had hc
    have ha := ih hua
    rw [Nat.mul_succ]
    omega

theorem wheel_prefix_exact {n q k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hn : 2∣n)
    (hw : ∀ p, Prime p → p<q → p∣n)
    (hd : d<1+2*q*k) :
    (lower n k d ↔ Pos S d) ∧ (upper n k d ↔ Pos S d) := by
  have hnot : ¬Unknown n k d := fun h => by
    have := unresolved_depth hg hn hw h
    omega
  have hb := bracket hg k
  refine ⟨⟨hb.1 d,?_⟩,⟨?_,hb.2 d⟩⟩
  · intro h
    by_cases hl : lower n k d
    · exact hl
    · exact False.elim (hnot ⟨hb.2 d h,hl⟩)
  · intro h
    by_cases hl : lower n k d
    · exact hb.1 d hl
    · exact False.elim (hnot ⟨h,hl⟩)

/-- Exactness for every n, without evenness or wheel hypotheses. -/
theorem prefix_exact {n k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hd : d≤k) :
    (lower n k d ↔ Pos S d) ∧ (upper n k d ↔ Pos S d) := by
  have hnot : ¬Unknown n k d := by
    intro h
    induction k generalizing d with
    | zero =>
      have := (unknown_candidate h).1
      omega
    | succ k ih =>
      obtain ⟨a,_,ha,hua,_,_⟩ := unresolved_predecessor hg h
      exact ih (by omega) hua
  have hb := bracket hg k
  refine ⟨⟨hb.1 d,?_⟩,⟨?_,hb.2 d⟩⟩
  · intro h
    by_cases hl : lower n k d
    · exact hl
    · exact False.elim (hnot ⟨hb.2 d h,hl⟩)
  · intro h
    by_cases hl : lower n k d
    · exact hb.1 d hl
    · exact False.elim (hnot ⟨h,hl⟩)

/-- First-round acceptance with any factor size: it is enough that all
earlier occurrences of every prime divisor are anchor-ineligible.
This is a larger unconditional minorant than the rough predicate. -/
theorem first_round_iff {n d : Nat} :
    lower n 1 d ↔ Candidate n d ∧
      ∀ p, Prime p → p∣n-d → ∀ a, a<d → Candidate n a → ¬p∣n-a := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro p hp hpd a had ha hpa
    exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpa (h.2 a ha.1 had ha)
  · rintro ⟨hd,h⟩
    refine ⟨hd,?_⟩
    intro a _ had ha
    exact (coprime_iff_no_common_prime (by have := hd.2.1; omega : 0<n-d)).mpr
      (fun p hp hpd => h p hp hpd a had ha)

/-- The earlier rejected row between two selected offsets must have
a different prime for each selected endpoint. These are actual marks,
not arbitrary vertices of a relaxation. -/
theorem selected_two_step {n k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hd : Pos S d) (hmiss : ¬lower n (k+1) d) :
    ∃ a r, 0<a ∧ a<r ∧ r<d ∧ S a ∧ ¬lower n k a ∧
      Candidate n r ∧ ¬S r ∧
      ¬Nat.Coprime (n-d) (n-r) ∧ ¬Nat.Coprime (n-r) (n-a) := by
  have hu : Unknown n (k+1) d := ⟨(bracket hg (k+1)).2 d hd,hmiss⟩
  obtain ⟨r,hr,hrd,hur,hopp,hc⟩ := unresolved_predecessor hg hu
  have hrej : ¬S r := fun h => (hopp.mp h) hd.2
  have hrc := unknown_candidate hur
  have hex : ∃ a, 0<a ∧ a<r ∧ S a ∧ ¬Nat.Coprime (n-r) (n-a) := by
    by_cases h : ∃ a, 0<a ∧ a<r ∧ S a ∧ ¬Nat.Coprime (n-r) (n-a)
    · exact h
    · exfalso
      apply hrej
      apply (hg r).mpr
      refine ⟨hrc.2.1,?_⟩
      intro a har hsa
      by_cases h0 : a=0
      · simpa [h0] using hrc.2.2
      · by_cases hc' : Nat.Coprime (n-r) (n-a)
        · exact hc'
        · exact False.elim (h ⟨a,by omega,har,hsa,hc'⟩)
  obtain ⟨a,ha,har,hsa,hca⟩ := hex
  have hmissA : ¬lower n k a := by
    intro hL
    cases k with
    | zero => exact hL
    | succ k =>
      exact hca (((upper_succ n k r).mp hur.1).2 a ha har hL)
  exact ⟨a,r,ha,har,hrd,hsa,hmissA,hrc,hrej,hc,hca⟩

theorem selected_two_step_primes {n q k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hn : 2∣n)
    (hw : ∀ p, Prime p → p<q → p∣n)
    (hd : Pos S d) (hmiss : ¬lower n (k+1) d) :
    ∃ a r p s, 0<a ∧ a<r ∧ r<d ∧ S a ∧ ¬lower n k a ∧
      Prime p ∧ Prime s ∧ p≠s ∧ q≤p ∧ q≤s ∧
      p∣n-d ∧ s∣n-a ∧ p*s∣n-r ∧
      2*p≤d-r ∧ 2*s≤r-a := by
  obtain ⟨a,r,ha,har,hrd,hsa,hmissA,hrc,_,hc,hca⟩ :=
    selected_two_step hg hd hmiss
  have hac := ((step_fixed hg a).mpr ⟨ha,hsa⟩).1
  have hdc := ((step_fixed hg d).mpr hd).1
  obtain ⟨p,hp,hpq,hpd,hpr,hpg⟩ := collision_gap hn hw hrc hdc hrd hc
  obtain ⟨s,hs,hsq,hsr,hsa',hsg⟩ := collision_gap hn hw hac hrc har hca
  have hpair := greedy_pairwise hg hd.2 hsa (by omega : d≠a)
  have hne : p≠s := by
    intro h
    exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpd (h ▸ hsa') hpair
  have hcop : Nat.Coprime p s := by
    apply (coprime_iff_no_common_prime (by have := hp.1; omega : 0<p)).mpr
    intro t ht htp hts
    rcases hp.2 t htp with h | h
    · have := ht.1
      omega
    · rcases hs.2 t hts with h' | h'
      · have := ht.1
        omega
      · omega
  have hprod : p*s∣n-r := hcop.mul_dvd_of_dvd_of_dvd hpr hsr
  exact ⟨a,r,p,s,ha,har,hrd,hsa,hmissA,hp,hs,hne,hpq,hsq,hpd,hsa',hprod,hpg,hsg⟩

/-- A missed selected vertex spends TWO wheel gaps per round. -/
theorem missed_selected_depth {n q k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hn : 2∣n)
    (hw : ∀ p, Prime p → p<q → p∣n)
    (hd : Pos S d) (hm : ¬lower n k d) : 1+4*q*k≤d := by
  induction k generalizing d with
  | zero =>
    have := hd.1
    omega
  | succ k ih =>
    obtain ⟨a,r,p,s,ha,har,hrd,hsa,hmA,_,_,_,hpq,hsq,_,_,_,hpg,hsg⟩ :=
      selected_two_step_primes hg hn hw hd hm
    have hdepth := ih ⟨ha,hsa⟩ hmA
    rw [Nat.mul_succ]
    omega

/-- Stronger exact prefix bound, using actual selected/rejected
alternation and not only the length of a collision path. -/
theorem wheel_prefix_exact_double {n q k d : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (hn : 2∣n)
    (hw : ∀ p, Prime p → p<q → p∣n)
    (hd : d<1+4*q*k) :
    (lower n k d ↔ Pos S d) ∧ (upper n k d ↔ Pos S d) := by
  have hb := bracket hg k
  have hL : ∀ a, a<1+4*q*k → Pos S a → lower n k a := by
    intro a ha hs
    by_cases hl : lower n k a
    · exact hl
    · have := missed_selected_depth hg hn hw hs hl
      omega
  refine ⟨⟨hb.1 d,hL d hd⟩,⟨?_,hb.2 d⟩⟩
  intro hu
  cases k with
  | zero =>
    have hh := hu.1
    omega
  | succ k =>
    have h := (upper_succ n k d).mp hu
    apply (step_fixed hg d).mp
    refine ⟨h.1,?_⟩
    intro a ha had hs
    exact h.2 a ha had (hL a (by omega) hs)

/-- Rough offsets are included in the first-round minorant, exactly. -/
theorem rough_in_first {n d : Nat} (hd : 0<d) (hdn : d<n)
    (hr : ∀ p, Prime p → p∣n-d → d<p) :
    lower n 1 d := by
  have hc : ∀ a, a<d → Nat.Coprime (n-d) (n-a) := by
    intro a had
    apply (coprime_iff_no_common_prime (by omega : 0<n-d)).mpr
    intro p hp hpd hpa
    have hdiv := Nat.dvd_sub hpa hpd
    rw [show n-a-(n-d)=d-a by omega] at hdiv
    have hle := Nat.le_of_dvd (by omega : 0<d-a) hdiv
    have := hr p hp hpd
    omega
  refine ⟨⟨hd,hdn,by simpa using hc 0 hd⟩,?_⟩
  intro a _ had _
  exact hc a had

/-- First-round membership in explicit residue coordinates. The
criterion contains no greedy state or owner assignment. -/
theorem first_round_residues {n d : Nat} :
    lower n 1 d ↔ Candidate n d ∧
      ∀ p, Prime p → p∣n-d → ∀ j, 0<j → j*p<d →
        ¬Nat.Coprime (n-(d-j*p)) n := by
  rw [first_round_iff]
  constructor
  · rintro ⟨hd,h⟩
    refine ⟨hd,?_⟩
    intro p hp hpd j hj hjd hcop
    have hpos := Nat.mul_pos hj (show 0<p by have := hp.1; omega)
    have ha : Candidate n (d-j*p) := ⟨by omega,by have := hd.2.1; omega,hcop⟩
    have hsum : n-(d-j*p)=n-d+j*p := by have := hd.2.1; omega
    have hp' : p∣n-(d-j*p) := by
      rw [hsum]
      exact Nat.dvd_add hpd (Nat.dvd_mul_left _ _)
    exact h p hp hpd _ (by omega) ha hp'
  · rintro ⟨hd,h⟩
    refine ⟨hd,?_⟩
    intro p hp hpd a had ha hpa
    have hgap := Nat.dvd_sub hpa hpd
    rw [show n-a-(n-d)=d-a by have := hd.2.1; omega] at hgap
    obtain ⟨j,hj⟩ := hgap
    have he : d-a=j*p := by rw [hj,Nat.mul_comm]
    have ha' := ha.1
    have hjpos : 0<j := by
      by_cases hz : j=0
      · simp [hz] at he
        omega
      · omega
    have hlt : j*p<d := by omega
    have hn := h p hp hpd j hjpos hlt
    rw [show d-j*p=a by omega] at hn
    exact hn ha.2.2

def recip (d : Nat) : Rat := (1:Rat) / Rat.ofInt (Int.ofNat d)

theorem recip_nonneg (d : Nat) : 0≤recip d := by
  have h : recip d = Rat.divInt 1 (Int.ofNat d) := by
    rw [Rat.divInt_eq_div]
    rfl
  rw [h]
  exact Rat.divInt_nonneg (by decide) (Int.natCast_nonneg _)

theorem harmonic_filter_le (xs : List Nat) (P Q : Nat → Bool)
    (h : ∀ d, P d=true → Q d=true) :
    harmonic (xs.filter P) ≤ harmonic (xs.filter Q) := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons d xs ih =>
    by_cases hp : P d=true
    · rw [List.filter_cons_of_pos hp,List.filter_cons_of_pos (h d hp)]
      change recip d + harmonic (xs.filter P) ≤ recip d + harmonic (xs.filter Q)
      exact Rat.add_le_add_left.mpr ih
    · rw [List.filter_cons_of_neg hp]
      by_cases hq : Q d=true
      · rw [List.filter_cons_of_pos hq]
        change harmonic (xs.filter P) ≤ recip d+harmonic (xs.filter Q)
        have hh := (Rat.add_le_add_right (c:=harmonic (xs.filter Q))).mpr (recip_nonneg d)
        rw [Rat.zero_add] at hh
        exact Rat.le_trans ih hh
      · rw [List.filter_cons_of_neg hq]
        exact ih

noncomputable def minorantCost (n k D : Nat) : Rat :=
  open Classical in
  harmonic ((List.range n).filter fun d => decide (d≤D ∧ lower n k d))

theorem minorant_le_cost {n : Nat} {S : Nat → Prop}
    (hg : Greedy n S) (k D : Nat) : minorantCost n k D ≤ greedyCost n S := by
  classical
  unfold minorantCost greedyCost greedySupport
  apply harmonic_filter_le
  intro d hd
  exact decide_eq_true ((bracket hg k).1 d (of_decide_eq_true hd).2)

theorem minorant_round_mono (n k D : Nat) :
    minorantCost n k D ≤ minorantCost n (k+1) D := by
  classical
  unfold minorantCost
  apply harmonic_filter_le
  intro d hd
  obtain ⟨hD,hL⟩ := of_decide_eq_true hd
  exact decide_eq_true ⟨hD,(monotone_round n k).1 d hL⟩

/-- An all-input sufficient analytic target on the greedy-free residue
criterion at ANY fixed or variable round count and cutoff.
The quantifiers are not weakened to density-one or exact primorials. -/
def MinorantDivergence (rounds cutoff : Nat → Nat) : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N≤n →
    Rat.ofInt (Int.ofNat C) ≤ minorantCost n (rounds n) (cutoff n)

theorem divergence_of_minorant {rounds cutoff : Nat → Nat}
    (h : MinorantDivergence rounds cutoff) : TranslatedDivergence := by
  intro C
  obtain ⟨N,hN⟩ := h C
  refine ⟨N,?_⟩
  intro n hn A hA
  exact Rat.le_trans (hN n hn) (minorant_le_cost (translated_to_greedy hA) _ _)

/-- Conversely at the exact depth, no numerical gap is hidden by the
minorant. This gives a certified equivalence, not a circular lower
bound at a fixed shallow depth. -/
theorem exact_minorant (n : Nat) {S : Nat → Prop} (hg : Greedy n S) :
    minorantCost n n n = greedyCost n S := by
  classical
  unfold minorantCost greedyCost greedySupport
  congr 1
  apply List.filter_congr
  intro d hd
  have hdn := List.mem_range.mp hd
  have he := (prefix_exact hg (by omega : d≤n)).1
  simp [he,show d≤n by omega,Pos]

theorem exact_depth_divergence :
    MinorantDivergence id id ↔ TranslatedDivergence := by
  constructor
  · exact divergence_of_minorant
  · intro h C
    obtain ⟨N,hN⟩ := h C
    refine ⟨N,?_⟩
    intro n hn
    have hg := selected_greedy n
    have ht := hN n hn _ (greedy_to_translated hg)
    rw [anchor_round_trip hg] at ht
    change Rat.ofInt (Int.ofNat C)≤minorantCost n n n
    rw [exact_minorant n hg]
    exact ht

/-- Executable arithmetic predicates for exact finite replay.
The proof above was not defined using this implementation. -/
def candidateBool (n d : Nat) : Bool :=
  decide (0<d ∧ d<n ∧ Nat.Coprime (n-d) n)

def stepBool (n : Nat) (T : Nat → Bool) (d : Nat) : Bool :=
  candidateBool n d &&
    (List.range d).all (fun a => (a==0) || !T a || decide (Nat.Coprime (n-d) (n-a)))

theorem candidateBool_spec (n d : Nat) :
    candidateBool n d=true ↔ Candidate n d := by
  simp [candidateBool,Candidate]

theorem stepBool_spec {n d : Nat} {T : Nat → Bool} {P : Nat → Prop}
    (h : ∀ a, T a=true ↔ P a) : stepBool n T d=true ↔ Step n P d := by
  simp only [stepBool,Bool.and_eq_true,candidateBool_spec,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨hd,hall⟩
    refine ⟨hd,?_⟩
    intro a ha had hP
    have ht := (h a).mpr hP
    rcases hall a had with (hz | hf) | hc
    · omega
    · simp [ht] at hf
    · exact hc
  · rintro ⟨hd,hall⟩
    refine ⟨hd,?_⟩
    intro a had
    by_cases ha : a=0
    · exact Or.inl (Or.inl ha)
    · by_cases ht : T a=true
      · exact Or.inr (hall a (by omega) had ((h a).mp ht))
      · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr ht))

def boolBounds (n : Nat) : Nat → (Nat → Bool) × (Nat → Bool)
  | 0 => (fun _ => false,candidateBool n)
  | k+1 =>
    let L := stepBool n (boolBounds n k).2
    (L,stepBool n L)

theorem bool_bounds_spec (n k : Nat) :
    (∀ d, (boolBounds n k).1 d=true ↔ lower n k d) ∧
      (∀ d, (boolBounds n k).2 d=true ↔ upper n k d) := by
  induction k with
  | zero =>
    exact ⟨fun _ => by simp [boolBounds,lower,bounds], candidateBool_spec n⟩
  | succ k ih =>
    have hl : ∀ d, (boolBounds n (k+1)).1 d=true ↔ lower n (k+1) d :=
      fun d => stepBool_spec ih.2
    exact ⟨hl,fun d => stepBool_spec hl⟩

/-- The first-round minorant strictly improves the ordinary rough
predicate: offset 5 at n=26 has the factor 3, yet is certified. -/
theorem first_round_strict :
    lower 26 1 5 ∧ Prime 3 ∧ 3∣26-5 ∧ 3≤5 := by
  exact ⟨((bool_bounds_spec 26 1).1 5).mp (by decide),
    ⟨by decide,fun d hd => by
      have hdle := Nat.le_of_dvd (by decide : 0<3) hd
      have hdz : d≠0 := by intro h; subst d; simp at hd
      have h : d=1 ∨ d=2 ∨ d=3 := by omega
      rcases h with h | h | h
      · exact Or.inl h
      · subst d
        exact False.elim ((by decide : ¬2∣3) hd)
      · exact Or.inr h⟩,by decide,by decide⟩

/-- A second pass genuinely discovers more accepted mass, even
strictly below the square-root boundary. -/
theorem second_round_strict :
    ¬lower 73 1 8 ∧ lower 73 2 8 ∧ 8*8<73 := by
  refine ⟨?_,((bool_bounds_spec 73 2).1 8).mp (by decide),by decide⟩
  intro h
  have hb := ((bool_bounds_spec 73 1).1 8).mpr h
  exact (by decide : ¬(boolBounds 73 1).1 8=true) hb

theorem upper_eq_step (n k d : Nat) :
    upper n k d ↔ Step n (lower n k) d := by
  cases k with
  | zero =>
    exact ⟨fun h => ⟨h,fun _ _ _ hF => False.elim hF⟩,fun h => h.1⟩
  | succ k => rfl

/-- Exact all-child recurrence: every earlier candidate collision has
a strictly earlier already certified rejection witness. This does
not mention actual greedy membership anywhere. -/
theorem lower_all_children (n k d : Nat) :
    lower n (k+1) d ↔ Candidate n d ∧
      ∀ r, r<d → Candidate n r → ¬Nat.Coprime (n-d) (n-r) →
      ∃ a, 0<a ∧ a<r ∧ lower n k a ∧ ¬Nat.Coprime (n-r) (n-a) := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro r hrd hrc hc
    by_cases hex : ∃ a, 0<a ∧ a<r ∧ lower n k a ∧ ¬Nat.Coprime (n-r) (n-a)
    · exact hex
    · exfalso
      have hU : upper n k r := (upper_eq_step n k r).mpr ⟨hrc,fun a ha har hl => by
        by_cases hcop : Nat.Coprime (n-r) (n-a)
        · exact hcop
        · exact False.elim (hex ⟨a,ha,har,hl,hcop⟩)⟩
      exact hc (h.2 r hrc.1 hrd hU)
  · rintro ⟨hd,h⟩
    refine ⟨hd,?_⟩
    intro r _ hrd hu
    by_cases hc : Nat.Coprime (n-d) (n-r)
    · exact hc
    · have hs := (upper_eq_step n k r).mp hu
      obtain ⟨a,ha,har,hl,hca⟩ := h r hrd hs.1 hc
      exact False.elim (hca (hs.2 a ha har hl))

theorem lower_mono_le (n : Nat) {j k : Nat} (h : j≤k) :
    Included (lower n j) (lower n k) := by
  induction k with
  | zero =>
    have he : j=0 := by omega
    subst j
    exact fun _ h => h
  | succ k ih =>
    by_cases he : j=k+1
    · subst j
      exact fun _ h => h
    · intro d hd
      exact (monotone_round n k).1 d (ih (by omega) d hd)

/-- A finite-rank certificate that may be constructed without solving
the greedy recurrence. ALL candidate collision children must be
covered by a lower-ranked certified witness. -/
structure RankCertificate (n : Nat) (F : Nat → Prop) (rank : Nat → Nat) : Prop where
  eligible : ∀ d, F d → Candidate n d
  positive : ∀ d, F d → 0<rank d
  children : ∀ d, F d → ∀ r, r<d → Candidate n r → ¬Nat.Coprime (n-d) (n-r) →
    ∃ a, 0<a ∧ a<r ∧ F a ∧ rank a<rank d ∧ ¬Nat.Coprime (n-r) (n-a)

theorem rank_certificate_sound {n : Nat} {F : Nat → Prop} {rank : Nat → Nat}
    (h : RankCertificate n F rank) (d : Nat) (hd : F d) :
    lower n (rank d) d := by
  have haux : ∀ t, ∀ d, rank d=t → F d → lower n t d := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro d hr hd
      have ht := h.positive d hd
      cases t with
      | zero => omega
      | succ k =>
        apply (lower_all_children n k d).mpr
        refine ⟨h.eligible d hd,?_⟩
        intro r hrd hrc hc
        obtain ⟨a,ha,har,hFa,hlt,hca⟩ := h.children d hd r hrd hrc hc
        have hl := ih (rank a) (by omega) a rfl hFa
        exact ⟨a,ha,har,lower_mono_le n (by omega) a hl,hca⟩
  exact haux (rank d) d rfl hd

/-- A fixed-rank certificate transfers its exact reciprocal weight
to the chosen finite-depth minorant, with no extra multiplicity. -/
theorem rank_certificate_cost {n k D : Nat} {F : Nat → Prop} {rank : Nat → Nat}
    (h : RankCertificate n F rank) (hk : ∀ d, F d → rank d≤k) :
    (open Classical in harmonic ((List.range n).filter fun d => decide (d≤D ∧ F d)))
      ≤ minorantCost n k D := by
  classical
  unfold minorantCost
  apply harmonic_filter_le
  intro d hd
  have he := of_decide_eq_true hd
  exact decide_eq_true ⟨he.1,
    lower_mono_le n (hk d he.2) d (rank_certificate_sound h d he.2)⟩

def FirstHitDivergence : Prop :=
  MinorantDivergence (fun _ => 1) (fun n => Nat.sqrt (n-1))

theorem first_hit_reduction (h : FirstHitDivergence) : TranslatedDivergence :=
  divergence_of_minorant h

#print axioms step_fixed
#print axioms bracket
#print axioms monotone_round
#print axioms unresolved_predecessor
#print axioms collision_gap
#print axioms unresolved_depth
#print axioms wheel_prefix_exact
#print axioms prefix_exact
#print axioms first_round_iff
#print axioms selected_two_step
#print axioms selected_two_step_primes
#print axioms missed_selected_depth
#print axioms wheel_prefix_exact_double
#print axioms rough_in_first
#print axioms first_round_residues
#print axioms harmonic_filter_le
#print axioms minorant_le_cost
#print axioms minorant_round_mono
#print axioms divergence_of_minorant
#print axioms exact_minorant
#print axioms exact_depth_divergence
#print axioms stepBool_spec
#print axioms bool_bounds_spec
#print axioms first_round_strict
#print axioms second_round_strict
#print axioms lower_all_children
#print axioms rank_certificate_sound
#print axioms rank_certificate_cost
#print axioms first_hit_reduction

end Erdos460.CausalPeeling
