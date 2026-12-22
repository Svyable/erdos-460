import ProblemSpec
open Finset
namespace Erdos460.SixReturns

/-- Positive offset s+p tested from the even mark n-s. -/
def sources (n s D : ℕ) : Finset ℕ :=
  (Icc 5 D).filter fun p => p.Prime ∧ ¬ p ∣ n-s

def labels (D : ℕ) : Finset ℕ := (Icc 3 D).filter Nat.Prime

noncomputable def mass (s : ℕ) (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / ((s+p : ℕ):ℝ)

def steps (short : Bool) : ℕ := if short then 4 else 6
noncomputable def rate (short : Bool) : ℝ := if short then 7/8 else 39/40

def Within (short : Bool) (n s : ℕ) (A : Finset ℕ) (q p : ℕ) : Prop :=
  ∃ m ∈ insert n A, q ∣ m ∧ ∃ j ∈ Icc 1 (steps short), s+p = n-m+2*j*q

noncomputable def groupAt (short : Bool) (n s D : ℕ) (A : Finset ℕ) (q : ℕ) : Finset ℕ :=
  open Classical in (sources n s D).filter (Within short n s A q)

abbrev Near : ℕ → ℕ → Finset ℕ → ℕ → ℕ → Prop := Within false
noncomputable abbrev fiber := groupAt false

private theorem unique {n q m b : ℕ} {A : Finset ℕ}
    (G : Greedy true n A) (hq : q.Prime) (hm : m ∈ insert n A) (hb : b ∈ insert n A)
    (dm : q ∣ m) (db : q ∣ b) : m = b := by
  by_contra h
  have bad := Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,dm,db⟩
  rcases mem_insert.mp hm with rfl | u <;> rcases mem_insert.mp hb with rfl | v
  · exact h rfl
  · exact bad (G.2.1 _ v rfl).symm
  · exact bad (G.2.1 _ u rfl)
  · exact bad (G.1.2 u v h)

/-- Omitting one class modulo three makes either return window contractive. -/
private theorem slots (short : Bool) (b s q : ℕ) (hq : q.Prime) (_lq : 3 ≤ q) :
    ∃ J : Finset ℕ, (∑ j ∈ J, (1:ℝ)/(2*j)) ≤ (if q = 3 then 2 else rate short : ℝ) ∧
      ∀ p j : ℕ, p.Prime → 5 ≤ p → j ∈ Icc 1 (steps short) → s+p = b+2*j*q → j ∈ J := by
  have lim : steps short ≤ 6 := by cases short <;> decide
  by_cases e : q = 3
  · refine ⟨{1,2,3,4,5,6},by norm_num [e],?_⟩
    intro p j _ _ hj _
    have := mem_Icc.mp hj
    simp only [mem_insert,mem_singleton]
    omega
  have h3 : ¬ 3 ∣ q := fun d => e ((hq.dvd_iff_eq (by decide : 3 ≠ 1)).mp d)
  have omitted : ∃ r : ℕ, 1 ≤ r ∧ r ≤ 3 ∧ (b+2*r*q)%3 = s%3 := by
    rw [Nat.dvd_iff_mod_eq_zero] at h3
    by_cases a : (b+2*1*q)%3 = s%3
    · exact ⟨1,by decide,by decide,a⟩
    by_cases c : (b+2*2*q)%3 = s%3
    · exact ⟨2,by decide,by decide,c⟩
    refine ⟨3,by decide,by decide,?_⟩
    have test : ∀ x y z : Fin 3, y.val ≠ 0 → ¬ (x.val+(2*y.val)%3)%3 = z.val → ¬ (x.val+(1*y.val)%3)%3 = z.val → (x.val+(0*y.val)%3)%3 = z.val := by decide
    rw [Nat.add_mod, Nat.mul_mod (2*1) q] at a
    rw [Nat.add_mod, Nat.mul_mod (2*2) q] at c
    rw [Nat.add_mod, Nat.mul_mod (2*3) q]
    have e := test ⟨b%3,by omega⟩ ⟨q%3,by omega⟩ ⟨s%3,by omega⟩ h3
    exact e a c
  obtain ⟨r,lo,hi,eq⟩ := omitted
  have avoid : ∀ p j : ℕ, p.Prime → 5 ≤ p → s+p = b+2*j*q → j ≠ r ∧ j ≠ r+3 := by
    intro p j hp lp t
    have h : ¬ 3 ∣ p := fun d => by
      have := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp d
      omega
    rw [Nat.dvd_iff_mod_eq_zero] at h
    constructor
    · intro a; rw [a] at t; omega
    · intro a; rw [a,show 2*(r+3)*q = 2*r*q + 6*q by ring] at t; omega
  interval_cases r <;> cases short
  · refine ⟨{2,3,5,6},by norm_num [e,rate],?_⟩
    intro p j hp lp hj t
    have := avoid p j hp lp t
    have hj' := mem_Icc.mp hj
    norm_num [steps] at hj'
    simp only [mem_insert,mem_singleton]
    omega
  · refine ⟨{2,3},by norm_num [e,rate],?_⟩
    intro p j hp lp hj t
    have := avoid p j hp lp t
    have hj' := mem_Icc.mp hj
    norm_num [steps] at hj'
    simp only [mem_insert,mem_singleton]
    omega
  · refine ⟨{1,3,4,6},by norm_num [e,rate],?_⟩
    intro p j hp lp hj t
    have := avoid p j hp lp t
    have hj' := mem_Icc.mp hj
    norm_num [steps] at hj'
    simp only [mem_insert,mem_singleton]
    omega
  · refine ⟨{1,3,4},by norm_num [e,rate],?_⟩
    intro p j hp lp hj t
    have := avoid p j hp lp t
    have hj' := mem_Icc.mp hj
    norm_num [steps] at hj'
    simp only [mem_insert,mem_singleton]
    omega
  · refine ⟨{1,2,4,5},by norm_num [e,rate],?_⟩
    intro p j hp lp hj t
    have := avoid p j hp lp t
    have hj' := mem_Icc.mp hj
    norm_num [steps] at hj'
    simp only [mem_insert,mem_singleton]
    omega
  · refine ⟨{1,2,4},by norm_num [e,rate],?_⟩
    intro p j hp lp hj t
    have := avoid p j hp lp t
    have hj' := mem_Icc.mp hj
    norm_num [steps] at hj'
    simp only [mem_insert,mem_singleton]
    omega

theorem group_bound (short : Bool) {n s D q : ℕ} {A : Finset ℕ}
    (G : Greedy true n A) (h : q ∈ labels D) :
    mass s (groupAt short n s D A q) ≤ rate short * (1/q) + (if q = 3 then 1 else 0) := by
  classical
  obtain ⟨ran,hq⟩ := mem_filter.mp h
  have lq := (mem_Icc.mp ran).1
  let P := groupAt short n s D A q
  by_cases empty : P = ∅
  · change mass s P ≤ _
    rw [empty,mass,sum_empty]
    have hr : 0 ≤ rate short := by cases short <;> norm_num [rate]
    split <;> positivity
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have mem : ∀ p ∈ P, p ∈ sources n s D ∧ Within short n s A q p := fun _ h => mem_filter.mp h
  obtain ⟨m,hm,dm,_⟩ := (mem a ha).2
  obtain ⟨J,cap,into⟩ := slots short (n-m) s q hq lq
  have ex : ∀ p ∈ P, ∃ j ∈ J, s+p = n-m+2*j*q := by
    intro p hp
    obtain ⟨src,b,hb,db,j,hj,t⟩ := mem p hp
    rw [unique G hq hb hm db dm] at t
    obtain ⟨i,pr,_⟩ := mem_filter.mp src
    exact ⟨j,into p j pr (mem_Icc.mp i).1 hj t,t⟩
  choose! f hf using ex
  have inj : Set.InjOn f (P : Set ℕ) := by
    intro p hp r hr e
    have t := (hf p hp).2
    rw [e] at t
    have := (hf r hr).2
    omega
  have bnd : mass s P ≤ (∑ j ∈ J, (1:ℝ)/(2*j)) * (1/q) := by
    rw [sum_mul,mass]
    apply sum_le_sum_of_injOn f inj (image_subset_iff.mpr (fun p hp => (hf p hp).1))
    · intro p hp
      have t := (hf p hp).2
      have jpos : 0 < f p := by
        obtain ⟨_,b,hb,db,j,hj,u⟩ := mem p hp
        rw [unique G hq hb hm db dm] at u
        have e : 2*f p*q = 2*j*q := by omega
        have := (mem_Icc.mp hj).1
        have := Nat.eq_of_mul_eq_mul_right hq.pos e
        omega
      rw [one_div_mul_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show 2*f p*q ≤ s+p by omega)
    · intros; positivity
  refine bnd.trans ((mul_le_mul_of_nonneg_right cap (by positivity : (0:ℝ) ≤ 1/q)).trans ?_)
  split
  · subst q; cases short <;> norm_num [rate]
  · simp

theorem fiber_bound {n s D q : ℕ} {A : Finset ℕ}
    (G : Greedy true n A) (h : q ∈ labels D) :
    mass s (fiber n s D A q) ≤ (39/40:ℝ) * (1/q) + (if q = 3 then 1 else 0) :=
  group_bound false G h

/-- A rejected prime probe with no blocker among the specified even returns. -/
noncomputable def outside (short : Bool) (n s D : ℕ) (A : Finset ℕ) : Finset ℕ :=
  open Classical in (sources n s D).filter fun p =>
    n-(s+p) ∉ A ∧ ∀ q ∈ insert 3 (sources n s D), ¬ Within short n s A q p

noncomputable abbrev distant := outside false

theorem account (short : Bool) {n s D : ℕ} {A : Finset ℕ} (G : Greedy true n A)
    (hs : s ≤ 1) (lo : 3 ≤ D) (hi : s+D < n) :
    (99/100 - rate short) * mass 0 (sources n s D) ≤ weight n A + mass s (outside short n s D A) + 102 := by
  classical
  let P := sources n s D
  let Q := insert 3 P
  let R := outside short n s D A
  let W := P.filter fun p => n-(s+p) ∈ A
  have pos : ∀ p ∈ P, 5 ≤ p ∧ p ≤ D :=
    fun _ h => mem_Icc.mp (mem_filter.mp h).1
  have paid : mass s W ≤ weight n A := by
    let f := fun p => n-(s+p)
    have inj : Set.InjOn f (W : Set ℕ) := by
      intro a ha b hb e
      have := pos a (mem_filter.mp ha).1
      have := pos b (mem_filter.mp hb).1
      unfold f at e
      omega
    unfold mass weight
    apply sum_le_sum_of_injOn f inj (image_subset_iff.mpr (fun _ h => (mem_filter.mp h).2))
    · intro p hp
      have := pos p (mem_filter.mp hp).1
      rw [show n-f p = s+p by unfold f; omega]
    · intros; positivity
  have cover : mass s P ≤ mass s W + mass s R + ∑ q ∈ Q, mass s (groupAt short n s D A q) := by
    let w := fun p : ℕ => (1:ℝ) / ((s+p : ℕ):ℝ)
    have nn : ∀ p, 0 ≤ w p := by intro p; unfold w; positivity
    have rdef : R = P.filter (fun p => n-(s+p) ∉ A ∧ ∀ q ∈ Q, ¬ Within short n s A q p) := rfl
    have fdef : ∀ q, groupAt short n s D A q = P.filter (Within short n s A q) := fun _ => rfl
    unfold mass
    rw [rdef,show W = P.filter (fun p => n-(s+p) ∈ A) from rfl]
    simp_rw [fdef, sum_filter]
    rw [sum_comm (s := Q), ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro p _
    have z : 0 ≤ ∑ q ∈ Q, if Within short n s A q p then w p else 0 :=
      sum_nonneg fun q _ => by split <;> simp [nn]
    by_cases a : n-(s+p) ∈ A
    · rw [ite_eq_left a]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by split <;> positivity)) z
    by_cases b : ∀ q ∈ Q, ¬ Within short n s A q p
    · rw [ite_eq_left (show n-(s+p) ∉ A ∧ ∀ q ∈ Q, ¬ Within short n s A q p from ⟨a,b⟩)]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by split <;> positivity)) z
    push Not at b
    obtain ⟨q,hq,t⟩ := b
    have u : w p ≤ ∑ r ∈ Q, if Within short n s A r p then w p else 0 := by
      have v := single_le_sum (f := fun r => if Within short n s A r p then w p else 0)
        (fun r _ => by split <;> simp [nn]) hq
      rwa [ite_eq_left t] at v
    exact le_add_of_nonneg_of_le (add_nonneg (by split <;> positivity) (by split <;> positivity)) u
  have bad3 : 3 ∉ P := fun h => by have := pos 3 h; omega
  have cost : (∑ q ∈ Q, mass s (groupAt short n s D A q)) ≤ 2 + rate short * mass 0 P := by
    unfold Q
    rw [sum_insert bad3]
    apply add_le_add
    · have t := group_bound short (s := s) (q := 3) (D := D) G
        (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,lo⟩,by decide⟩)
      exact t.trans (by cases short <;> norm_num [rate])
    · unfold mass
      rw [mul_sum]
      apply sum_le_sum
      intro q hq
      have l := pos q hq
      have t := group_bound short (s := s) (q := q) (D := D) G
        (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,l.2⟩,(mem_filter.mp hq).2.1⟩)
      simpa [mass,show q ≠ 3 by omega] using t
  have cmp : 99/100 * mass 0 P ≤ mass s P + 100 := by
    have t : 99/100 * mass 0 P ≤ mass s P + ∑ p ∈ P, (if p < 100 then (1:ℝ) else 0) := by
      unfold mass
      rw [mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro p hp
      have l := pos p hp
      have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
      rw [zero_add]
      split
      · have u : 1 / (p:ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
          (by exact_mod_cast (show 1 ≤ p by omega)) |>.trans (by norm_num)
        linarith [show (0:ℝ) ≤ 1 / ((s+p : ℕ):ℝ) by positivity]
      · rw [add_zero,← mul_div_assoc,mul_one,div_le_div_iff₀ hp0 (by exact_mod_cast (show 0 < s+p by omega))]
        push_cast
        have ls : (s:ℝ) ≤ 1 := by exact_mod_cast hs
        have lp : (100:ℝ) ≤ p := by exact_mod_cast (show 100 ≤ p by omega)
        linarith
    apply t.trans
    apply add_le_add le_rfl
    rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one]
    have b : P.filter (fun p => p < 100) ⊆ range 100 :=
      fun _ h => mem_range.mpr (mem_filter.mp h).2
    exact_mod_cast (card_le_card b).trans_eq (card_range 100)
  have hn : 0 ≤ mass 0 P := by unfold mass; positivity
  change (99/100 - rate short) * mass 0 P ≤ weight n A + mass s R + 102
  rw [sub_mul]
  linarith

theorem ledger {n s D : ℕ} {A : Finset ℕ} (G : Greedy true n A)
    (hs : s ≤ 1) (lo : 3 ≤ D) (hi : s+D < n) :
    mass 0 (sources n s D) ≤ 100 * (weight n A + mass s (distant n s D A) + 102) := by
  have t := account false G hs lo hi
  norm_num [rate] at t
  have u : 0 ≤ mass 0 (sources n s D) := by unfold mass; positivity
  unfold distant
  linarith

/-- A genuine rejected row has a blocker. Every one is at least the prescribed number of
prime steps away, including when the earlier mark is the anchor. -/
theorem outside_gap (short : Bool) {n s D p : ℕ} {A : Finset ℕ} (G : Greedy true n A)
    (hs : s ≤ 1) (even : 2 ∣ n-s) (hi : s+D < n) (h : p ∈ outside short n s D A) :
    (∃ m ∈ insert n A, n-(s+p) < m ∧ ¬ Nat.Coprime (n-(s+p)) m) ∧
    ∀ m ∈ insert n A, n-(s+p) < m → ∀ q : ℕ, q.Prime → q ∣ m → q ∣ n-(s+p) →
      (q ∈ sources n s D ∨ q = 3) ∧ (2*(steps short+1))*q ≤ m-(n-(s+p)) := by
  classical
  obtain ⟨hp,rej,near⟩ := mem_filter.mp h
  obtain ⟨ran,pr,pn⟩ := mem_filter.mp hp
  obtain ⟨lp,up⟩ := mem_Icc.mp ran
  constructor
  · by_contra no
    apply rej
    apply G.2.2 _ (mem_Ico.mpr (by omega))
    · intro _
      exact Classical.byContradiction fun t => no ⟨n,mem_insert_self _ _,by omega,t⟩
    · intro m hm lm
      exact Classical.byContradiction fun t => no ⟨m,mem_insert_of_mem hm,lm,t⟩
  intro m hm lm q hq qm qd
  have mn : m ≤ n := by
    rcases mem_insert.mp hm with e | ha
    · omega
    · exact (mem_Ico.mp (G.1.1 ha)).2.le
  have odd : ¬ 2 ∣ n-(s+p) := by
    intro d
    have t := Nat.dvd_sub even d
    rw [show n-s-(n-(s+p)) = p by omega] at t
    have := (pr.dvd_iff_eq (by decide : 2 ≠ 1)).mp t
    omega
  have me : ¬ 2 ∣ m := by
    intro d
    have eq : m = n-s := by
      by_cases z : s = 0
      · subst s
        rcases mem_insert.mp hm with e | ha
        · omega
        · exact False.elim (selected_avoids_prime_of_dvd_n G ha Nat.prime_two even d)
      · have e : s = 1 := by omega
        subst s
        have top : n-1 ∈ roughSet n := by
          refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),Or.inr ?_⟩
          intro r hr _
          have := hr.two_le
          omega
        exact unique G Nat.prime_two hm (mem_insert_of_mem (rough_forced G top)) d even
    have t : m-(n-(s+p)) = p := by omega
    have v := Nat.dvd_sub qm qd
    rw [t] at v
    have := (pr.dvd_iff_eq hq.ne_one).mp v
    exact pn (by rw [← eq,this]; exact qm)
  let g := m-(n-(s+p))
  have d : q ∣ g := Nat.dvd_sub qm qd
  have two : 2 ∣ g := by unfold g; omega
  have q2 : q ≠ 2 := fun e => me (e ▸ qm)
  have co := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm q2)
  obtain ⟨j,eq⟩ := co.mul_dvd_of_dvd_of_dvd two d
  have gp : 0 < g := Nat.sub_pos_of_lt lm
  have jp : 1 ≤ j := Nat.pos_of_ne_zero (by intro u; rw [u,mul_zero] at eq; omega)
  have le := Nat.le_of_dvd gp (show 2*q ∣ g from ⟨j,eq⟩)
  have small : q < p := by unfold g at le; omega
  have miss : ¬ q ∣ n-s := by
    intro nq
    have t := Nat.dvd_sub nq qd
    rw [show n-s-(n-(s+p)) = p by omega] at t
    have := (pr.dvd_iff_eq hq.ne_one).mp t
    omega
  have src : q ∈ sources n s D ∨ q = 3 := by
    by_cases u : q = 3
    · exact Or.inr u
    have q5 : 5 ≤ q := by
      have := hq.two_le
      have ne : q ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hq)
      omega
    exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨q5,by omega⟩,hq,miss⟩)
  have far : steps short+1 ≤ j := by
    by_contra bad
    apply near q (mem_insert.mpr src.symm)
    refine ⟨m,hm,qm,j,mem_Icc.mpr ⟨jp,by omega⟩,?_⟩
    rw [show 2*j*q = 2*q*j by ring,← eq]
    unfold g
    omega
  have l := Nat.mul_le_mul_left (2*q) far
  rw [show 2*q*(steps short+1) = (2*(steps short+1))*q by ring] at l
  exact ⟨src,by unfold g at eq; omega⟩

theorem far_only {n s D p : ℕ} {A : Finset ℕ} (G : Greedy true n A)
    (hs : s ≤ 1) (even : 2 ∣ n-s) (hi : s+D < n) (h : p ∈ distant n s D A) :
    (∃ m ∈ insert n A, n-(s+p) < m ∧ ¬ Nat.Coprime (n-(s+p)) m) ∧
    ∀ m ∈ insert n A, n-(s+p) < m → ∀ q : ℕ, q.Prime → q ∣ m → q ∣ n-(s+p) →
      (q ∈ sources n s D ∨ q = 3) ∧ 14*q ≤ m-(n-(s+p)) :=
  outside_gap false G hs even hi h

end Erdos460.SixReturns
#print axioms Erdos460.SixReturns.fiber_bound
#print axioms Erdos460.SixReturns.ledger
#print axioms Erdos460.SixReturns.far_only
#print axioms Erdos460.SixReturns.account
#print axioms Erdos460.SixReturns.outside_gap
