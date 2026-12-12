import AcquisitionFixedPoint

namespace Erdos460.Acquisition.PrefixCompletion

def Complete (n D : Nat) (S : Nat → Prop) (d : Nat) : Prop :=
  (d ≤ D ∧ S d) ∨
    (D < d ∧ d < n ∧
      (n-d = 1 ∨ (Prime (n-d) ∧
        ∀ a, a ≤ D → S a → ¬ (n-d) ∣ n-a)))

/-- Unordered maximality: an omitted mark has a conflict somewhere.
Unlike the greedy rule, no direction of the conflict is required. -/
def Maximal (n : Nat) (T : Nat → Prop) : Prop :=
  (∀ d, T d → d<n) ∧
  (∀ a b, T a → T b → a≠b → Nat.Coprime (n-a) (n-b)) ∧
  ∀ d, d<n → ¬T d → ∃ a, T a ∧ a≠d ∧ ¬Nat.Coprime (n-d) (n-a)

theorem prefix_agreement {n D d : Nat} {S : Nat → Prop} (hd : d≤D) :
    Complete n D S d ↔ S d := by
  constructor
  · rintro (h|h)
    · exact h.2
    · omega
  · intro h
    exact Or.inl ⟨hd,h⟩

private theorem prime_coprime_of_not_dvd {p m : Nat} (hp : Prime p)
    (h : ¬ p∣m) : Nat.Coprime p m := by
  apply (coprime_iff_no_common_prime (by have := hp.1; omega : 0<p)).mpr
  intro q hq hqp hqm
  rcases hp.2 q hqp with he|he
  · have := hq.1
    omega
  · exact h (he ▸ hqm)

private theorem prime_coprime_prime {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p≠q) : Nat.Coprime p q := by
  apply prime_coprime_of_not_dvd hp
  intro h
  rcases hq.2 p h with he|he
  · have := hp.1
    omega
  · exact hne he

theorem complete_inside {n D : Nat} {S : Nat → Prop} (h : Greedy n S)
    {d : Nat} (hd : Complete n D S d) : d<n := by
  rcases hd with hd|hd
  · exact ((h d).mp hd.2).1
  · exact hd.2.1

private theorem tail_prefix_coprime {n D a b : Nat} {S : Nat → Prop}
    (ha : a≤D ∧ S a)
    (hb : n-b=1 ∨ (Prime (n-b) ∧
      ∀ a, a≤D → S a → ¬(n-b)∣n-a)) :
    Nat.Coprime (n-b) (n-a) := by
  rcases hb with h|⟨hp,hn⟩
  · simp [h]
  · exact prime_coprime_of_not_dvd hp (hn a ha.1 ha.2)

theorem complete_pairwise {n D : Nat} {S : Nat → Prop} (h : Greedy n S)
    {a b : Nat} (ha : Complete n D S a) (hb : Complete n D S b)
    (hne : a≠b) : Nat.Coprime (n-a) (n-b) := by
  have han := complete_inside h ha
  have hbn := complete_inside h hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact greedy_pairwise h ha.2 hb.2 hne
  · exact (tail_prefix_coprime ha hb.2.2).symm
  · exact tail_prefix_coprime hb ha.2.2
  · rcases ha.2.2 with ha|⟨ha,_⟩
    · simp [ha]
    · rcases hb.2.2 with hb|⟨hb,_⟩
      · simp [hb]
      · exact prime_coprime_prime ha hb (by omega)

theorem complete_saturation {n D : Nat} {S : Nat → Prop} (h : Greedy n S)
    {d : Nat} (hd : d<n) (hn : ¬Complete n D S d) :
    ∃ a, Complete n D S a ∧ a≠d ∧ ¬Nat.Coprime (n-d) (n-a) := by
  classical
  by_cases hD : d≤D
  · have hS : ¬S d := fun hs => hn (Or.inl ⟨hD,hs⟩)
    by_cases he : ∃ a, a<d ∧ S a ∧ ¬Nat.Coprime (n-d) (n-a)
    · obtain ⟨a,ha,hs,hc⟩ := he
      exact ⟨a,Or.inl ⟨by omega,hs⟩,by omega,hc⟩
    · exfalso
      apply hS
      apply (h d).mpr
      refine ⟨hd,?_⟩
      intro a ha hs
      by_cases hc : Nat.Coprime (n-d) (n-a)
      · exact hc
      · exact False.elim (he ⟨a,ha,hs,hc⟩)
  · have hm : 1<n-d := by
      by_cases he : n-d=1
      · exact False.elim (hn (Or.inr ⟨by omega,hd,Or.inl he⟩))
      · omega
    obtain ⟨p,hp,hpd⟩ := prime_factor hm
    by_cases he : ∃ a, a≤D ∧ S a ∧ p∣n-a
    · obtain ⟨a,ha,hs,hpa⟩ := he
      exact ⟨a,Or.inl ⟨ha,hs⟩,by omega,
        Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpa⟩
    · have hpref : ∀ a, a≤D → S a → ¬p∣n-a :=
        fun a ha hs hpa => he ⟨a,ha,hs,hpa⟩
      have hple := Nat.le_of_dvd (by omega : 0<n-d) hpd
      have hp0 := hp.1
      let a := n-p
      have han : a<n := by dsimp [a]; omega
      have hpa : n-a=p := by dsimp [a]; omega
      have haD : D<a := by
        by_cases hle : a≤D
        · have hs : S a := by
            apply (h a).mpr
            refine ⟨han,?_⟩
            intro b hb hsb
            rw [hpa]
            exact prime_coprime_of_not_dvd hp (hpref b (by omega) hsb)
          exact False.elim (hpref a hle hs (by rw [hpa]; exact Nat.dvd_refl _))
        · omega
      have ha : Complete n D S a := by
        right
        refine ⟨haD,han,Or.inr ?_⟩
        rw [hpa]
        exact ⟨hp,hpref⟩
      have hne : a≠d := fun eq => hn (eq ▸ ha)
      exact ⟨a,ha,hne,Nat.not_coprime_of_dvd_of_dvd hp.1 hpd (by rw [hpa]; exact Nat.dvd_refl _)⟩

theorem complete_maximal {n D : Nat} {S : Nat → Prop} (h : Greedy n S) :
    Maximal n (Complete n D S) :=
  ⟨fun _ hd => complete_inside h hd,
   fun _ _ ha hb hne => complete_pairwise h ha hb hne,
   fun _ hd hn => complete_saturation h hd hn⟩

/-- The true scan at an endpoint divisible by every integer through D
has exactly the offset-one positive prefix, independently of its tail. -/
theorem wheel_prefix {n D d : Nat} {S : Nat → Prop} (h : Greedy n S)
    (hn : 1<n) (hw : ∀ r, 1≤r → r≤D → r∣n)
    (hd : 0<d) (hD : d≤D) : S d ↔ d=1 := by
  constructor
  · intro hs
    by_cases he : d=1
    · exact he
    · have hdn := ((h d).mp hs).1
      have hc := ((h d).mp hs).2 0 hd (greedy_zero h (by omega))
      have hdv := hw d (by omega) hD
      have hdd : d∣n-d := Nat.dvd_sub hdv (Nat.dvd_refl d)
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by omega : 1<d) hdd hdv hc)
  · intro he
    subst d
    apply (h 1).mpr
    refine ⟨hn,?_⟩
    intro a ha _
    have ha0 : a=0 := by omega
    subst a
    apply (coprime_iff_no_common_prime (by omega : 0<n-1)).mpr
    intro p hp hp1 hpn
    have hh := Nat.dvd_sub hpn hp1
    simp only [Nat.sub_zero] at hh
    rw [show n-(n-1)=1 by omega,Nat.dvd_one] at hh
    have := hp.1
    omega

/-- Force the first prime beyond the wheel as a composite mark.
The completion necessarily omits it, although it is maximal. -/
theorem forced_composite_disagreement {n q r : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hq : Prime q) (hr : Prime r) (_hqr : q<r)
    (hn : q+r*r<n)
    (hw : ∀ t, 1≤t → t<q → t∣n)
    (hqnot : ¬q∣n) (hr2 : r*r∣n-q) :
    S q ∧ ¬Complete n (q-1) S q := by
  have hq0 := hq.1
  have hr0 := hr.1
  have hrough : ∀ p, Prime p → p∣n-q → q<p := by
    intro p hp hpd
    by_cases hlt : q<p
    · exact hlt
    · by_cases he : p=q
      · subst p
        exact False.elim (hqnot (by
          have hh := Nat.dvd_add hpd (Nat.dvd_refl q)
          rwa [Nat.sub_add_cancel (by omega : q≤n)] at hh))
      · have hpn := hw p (by have := hp.1; omega) (by omega)
        have hpq := Nat.dvd_sub hpn hpd
        rw [show n-(n-q)=q by omega] at hpq
        rcases hq.2 p hpq with he'|he'
        · have := hp.1
          omega
        · exact False.elim (he he')
  have hs : S q := by
    apply (h q).mpr
    refine ⟨by omega,?_⟩
    intro a ha hsa
    apply (coprime_iff_no_common_prime (by omega : 0<n-q)).mpr
    intro p hp hpd hpa
    have hgap := Nat.dvd_sub hpa hpd
    rw [show n-a-(n-q)=q-a by omega] at hgap
    have hle := Nat.le_of_dvd (by omega : 0<q-a) hgap
    have := hrough p hp hpd
    omega
  refine ⟨hs,?_⟩
  intro hc
  rcases hc with hc|hc
  · omega
  · rcases hc.2.2 with hu|⟨hp,_⟩
    · have hprod : 0<r*r := Nat.mul_pos (by omega) (by omega)
      omega
    · have hrd : r∣n-q := Nat.dvd_trans (Nat.dvd_mul_right r r) hr2
      have hneq := hp.2 r hrd
      rcases hneq with he|he
      · omega
      · have hmul : r≤r*r := by
          have hh := Nat.mul_le_mul_left r (show 1≤r by omega)
          simpa using hh
        omega

private def recip (d : Nat) : Rat := (1:Rat) / Rat.ofInt (Int.ofNat d)

private theorem recip_nonneg (d : Nat) : 0≤recip d := by
  have h : recip d = Rat.divInt 1 (Int.ofNat d) := by
    rw [Rat.divInt_eq_div]
    rfl
  rw [h]
  exact Rat.divInt_nonneg (by decide) (Int.natCast_nonneg _)

private theorem cover_filter (xs : List Nat) (P Q R : Nat → Bool)
    (h : ∀ d, P d=true → Q d=true ∨ R d=true) :
    harmonic (xs.filter P) ≤ harmonic (xs.filter Q)+harmonic (xs.filter R) := by
  induction xs with
  | nil => change (0:Rat) ≤ 0+0; rw [Rat.add_zero]; exact Rat.le_refl
  | cons d xs ih =>
    have hn := recip_nonneg d
    let A := harmonic (xs.filter P)
    let B := harmonic (xs.filter Q)
    let C := harmonic (xs.filter R)
    let w := recip d
    have hb : B+C≤w+(B+C) := by
      have hh := (Rat.add_le_add_right (c:=B+C)).mpr hn
      simpa only [Rat.zero_add] using hh
    have hbc : B+C≤B+(w+C) := by
      rw [Rat.add_left_comm B w C]
      exact hb
    have hw : w+A≤w+(B+C) := Rat.add_le_add_left.mpr ih
    by_cases hp : P d=true <;> by_cases hq : Q d=true <;> by_cases hr : R d=true
    · rw [List.filter_cons_of_pos hp,List.filter_cons_of_pos hq,List.filter_cons_of_pos hr]
      change w+A≤(w+B)+(w+C)
      rw [Rat.add_assoc]
      exact Rat.le_trans hw (Rat.add_le_add_left.mpr hbc)
    · rw [List.filter_cons_of_pos hp,List.filter_cons_of_pos hq,List.filter_cons_of_neg hr]
      change w+A≤(w+B)+C
      rw [Rat.add_assoc]
      exact hw
    · rw [List.filter_cons_of_pos hp,List.filter_cons_of_neg hq,List.filter_cons_of_pos hr]
      change w+A≤B+(w+C)
      rw [Rat.add_left_comm B w C]
      exact hw
    · exact False.elim ((h d hp).elim hq hr)
    · rw [List.filter_cons_of_neg hp,List.filter_cons_of_pos hq,List.filter_cons_of_pos hr]
      change A≤(w+B)+(w+C)
      rw [Rat.add_assoc]
      exact Rat.le_trans ih (Rat.le_trans hbc
        (by simpa only [Rat.zero_add] using
          (Rat.add_le_add_right (c:=B+(w+C))).mpr hn))
    · rw [List.filter_cons_of_neg hp,List.filter_cons_of_pos hq,List.filter_cons_of_neg hr]
      change A≤(w+B)+C
      rw [Rat.add_assoc]
      exact Rat.le_trans ih hb
    · rw [List.filter_cons_of_neg hp,List.filter_cons_of_neg hq,List.filter_cons_of_pos hr]
      change A≤B+(w+C)
      exact Rat.le_trans ih hbc
    · rw [List.filter_cons_of_neg hp,List.filter_cons_of_neg hq,List.filter_cons_of_neg hr]
      exact ih

noncomputable def prefixCost (n D : Nat) (S : Nat → Prop) : Rat :=
  greedyCost n (fun d => d≤D ∧ S d)

noncomputable def primeUnitEnvelope (n : Nat) : Rat :=
  greedyCost n (fun d => Prime (n-d) ∨ n-d=1)

theorem complete_cost_bound (n D : Nat) (S : Nat → Prop) :
    greedyCost n (Complete n D S) ≤ prefixCost n D S + primeUnitEnvelope n := by
  classical
  unfold prefixCost primeUnitEnvelope greedyCost greedySupport
  apply cover_filter
  intro d hd
  simp only [decide_eq_true_eq] at hd ⊢
  obtain ⟨hp,hc⟩ := hd
  rcases hc with hc|hc
  · exact Or.inl ⟨hp,hc⟩
  · have he : Prime (n-d) ∨ n-d=1 := by
      rcases hc.2.2 with he|he
      · exact Or.inr he
      · exact Or.inl he.1
    exact Or.inr ⟨hp,he⟩

private theorem only_one_filter (n : Nat) (hn : 1<n) :
    (List.range n).filter (fun d => decide (d=1)) = [1] := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.filter_append]
    by_cases he : n=1
    · subst n
      decide
    · have h1 : 1<n := by omega
      rw [ih h1]
      simp [he]

theorem wheel_prefix_cost {n D : Nat} {S : Nat → Prop} (h : Greedy n S)
    (hn : 1<n) (hD : 1≤D) (hw : ∀ r, 1≤r → r≤D → r∣n) :
    prefixCost n D S = 1 := by
  classical
  unfold prefixCost greedyCost greedySupport
  calc
    _ = harmonic ((List.range n).filter (fun d => decide (d=1))) := by
      congr 1
      apply List.filter_congr
      intro d _
      by_cases hp : 0<d ∧ d≤D
      · have hh := wheel_prefix h hn hw hp.1 hp.2
        simp [hp.1,hp.2,hh]
      · have hne : d≠1 := by
          intro he
          subst d
          exact hp ⟨by decide,hD⟩
        have hnone : ¬(0<d ∧ d≤D ∧ S d) := fun ht => hp ⟨ht.1,ht.2.1⟩
        simp [hnone,hne]
    _ = 1 := by
      rw [only_one_filter n hn]
      unfold harmonic
      change (1:Rat) / 1 + 0 = 1
      rw [Rat.add_zero]
      have hh := Rat.div_mul_cancel (a:=(1:Rat)) (b:=(1:Rat)) (by decide)
      rwa [Rat.mul_one] at hh

theorem wheel_completion_bound {n D : Nat} {S : Nat → Prop} (h : Greedy n S)
    (hn : 1<n) (hD : 1≤D) (hw : ∀ r, 1≤r → r≤D → r∣n) :
    greedyCost n (Complete n D S) ≤ 1+primeUnitEnvelope n := by
  have hh := complete_cost_bound n D S
  rw [wheel_prefix_cost h hn hD hw] at hh
  exact hh

#print axioms complete_cost_bound
#print axioms wheel_prefix_cost
#print axioms wheel_completion_bound
#print axioms prefix_agreement
#print axioms complete_pairwise
#print axioms complete_saturation
#print axioms complete_maximal
#print axioms wheel_prefix
#print axioms forced_composite_disagreement
end Erdos460.Acquisition.PrefixCompletion

