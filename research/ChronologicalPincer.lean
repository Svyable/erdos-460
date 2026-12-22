import research.ChronologyArithmetic
import research.ExceptionGrowth
import research.LargeLabelDecay

/-! The same prime probes as SixReturns, but an owner also pays all
returns no later than eighteen times its own offset. -/
open Finset
namespace Erdos460.Chronology
open SixReturns (mass sources labels)

def Near18 (n s : ℕ) (A : Finset ℕ) (q p : ℕ) : Prop :=
  ∃ m ∈ insert n A, q ∣ m ∧ ∃ j : ℕ, 0 < j ∧
    s+p = n-m+2*j*q ∧ (j ≤ 6 ∨ s+p ≤ 18*(n-m))

noncomputable def fiber18 (n s D : ℕ) (A : Finset ℕ) (q : ℕ) : Finset ℕ :=
  open Classical in (sources n s D).filter (Near18 n s A q)

noncomputable def distant18 (n s D : ℕ) (A : Finset ℕ) : Finset ℕ :=
  open Classical in (sources n s D).filter fun p =>
    n-(s+p) ∉ A ∧ ∀ q ∈ insert 3 (sources n s D), ¬ Near18 n s A q p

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

private theorem omitted_residue (b s q : ℕ) (hq : q.Prime) (ne : q ≠ 3) :
    ∃ r < 3, ∀ p j : ℕ, p.Prime → 5 ≤ p → s+p = b+2*j*q → j%3 ≠ r := by
  have nd : ¬ 3 ∣ q := fun d => ne ((hq.dvd_iff_eq (by decide : 3 ≠ 1)).mp d)
  have nq : q%3 ≠ 0 := by rwa [Nat.dvd_iff_mod_eq_zero] at nd
  have test : ∀ x y z : Fin 3, y.val ≠ 0 → ∃ r : Fin 3,
      (x.val+((2*r.val)%3*y.val)%3)%3=z.val := by decide
  obtain ⟨r,hr⟩ := test ⟨b%3,by omega⟩ ⟨q%3,by omega⟩ ⟨s%3,by omega⟩ nq
  refine ⟨r.val,r.isLt,?_⟩
  intro p j pr lp eq bad
  have rem : (b+2*j*q)%3 = s%3 := by
    rw [Nat.add_mod, Nat.mul_mod (2*j) q, Nat.mul_mod 2 j,bad]
    simpa using hr
  have np : ¬ 3 ∣ p := fun d => by
    have := (pr.dvd_iff_eq (by decide : 3 ≠ 1)).mp d
    omega
  rw [Nat.dvd_iff_mod_eq_zero] at np
  rw [←eq,Nat.add_mod] at rem
  omega

theorem fiber18_bound {n s D q : ℕ} {A : Finset ℕ}
    (G : Greedy true n A) (h : q ∈ labels D) :
    mass s (fiber18 n s D A q) ≤ (39/40:ℝ)*(1/q) + (if q=3 then 1 else 0) := by
  classical
  obtain ⟨ran,hq⟩ := mem_filter.mp h
  have qpos : 0<q := hq.pos
  have qR : 0<(q:ℝ) := by exact_mod_cast qpos
  let P := fiber18 n s D A q
  by_cases allold : P ⊆ SixReturns.fiber n s D A q
  · exact (sum_le_sum_of_subset_of_nonneg allold (by intros; positivity)).trans
      (SixReturns.fiber_bound G h)
  have ex : ∃ p∈P, p ∉ SixReturns.fiber n s D A q := by
    by_contra! no
    exact allold (fun p hp => no p hp)
  obtain ⟨p0,hp0,no⟩ := ex
  obtain ⟨_,m,hm,dm,j0,jpos,eq0,near0⟩ := mem_filter.mp hp0
  have jlong : 6 < j0 := by
    by_contra! short
    apply no
    exact mem_filter.mpr ⟨(mem_filter.mp hp0).1,m,hm,dm,j0,mem_Icc.mpr ⟨jpos,short⟩,eq0⟩
  let b := n-m
  have gap : 2*j0*q ≤ 17*b := by
    have t := near0.resolve_left (by omega)
    unfold b
    omega
  have qb : 14*q ≤ 17*b := by
    have t := Nat.mul_le_mul_right q (show 14 ≤ 2*j0 by omega)
    exact t.trans gap
  have bp : 0 < b := by
    by_contra! hn
    simp [show b=0 by omega] at qb
    exact hq.ne_zero (by omega)
  let J := 17*b/(2*q)
  have hJ : 7 ≤ J := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0<2*q)).mpr
    omega
  have Jbound : J*(2*q) ≤ 17*b := Nat.div_mul_le_self _ _
  have data : ∀ p ∈ P, ∃ j : ℕ, 0 < j ∧ j ≤ J ∧ s+p=b+2*j*q := by
    intro p hp
    obtain ⟨_,u,hu,du,j,jp,eq,near⟩ := mem_filter.mp hp
    rw [unique G hq hu hm du dm] at eq near
    change s+p=b+2*j*q at eq
    have jj : 2*j*q ≤ 17*b := by
      rcases near with short | close
      · exact (Nat.mul_le_mul_right q (show 2*j ≤ 14 by omega)).trans qb
      · unfold b at eq
        unfold b
        omega
    exact ⟨j,jp,(Nat.le_div_iff_mul_le (by positivity : 0<2*q)).mpr (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using jj),eq⟩
  choose! j hj using data
  let f := fun p => j p-1
  have fJ : ∀ p ∈ P, f p ∈ range J := by
    intro p hp
    have d := hj p hp
    exact mem_range.mpr (by unfold f; omega)
  have inj : Set.InjOn f (P : Set ℕ) := by
    intro p hp z hz e
    have d := hj p hp
    have t := hj z hz
    have je : j p=j z := by unfold f at e; omega
    rw [je] at d
    omega
  let x : ℝ := (b:ℝ)/(2*(q:ℝ))
  have xp : 0 < x := by unfold x; positivity
  have scale : (J:ℝ) ≤ 17*x := by
    unfold x
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0<2*(q:ℝ))).mpr
    have h : (J:ℝ)*(2*(q:ℝ)) ≤ 17*(b:ℝ) := by exact_mod_cast Jbound
    exact h
  have eqterm : ∀ p ∈ P, 1/((s+p:ℕ):ℝ)=(1/(2*(q:ℝ)))*(1/(x+(f p:ℝ)+1)) := by
    intro p hp
    obtain ⟨jp,_,e⟩ := hj p hp
    have ef : f p+1=j p := by unfold f; omega
    have t : ((s+p:ℕ):ℝ) = (2*(q:ℝ))*(x+(f p:ℝ)+1) := by
      have er : ((s+p:ℕ):ℝ) = (b:ℝ)+2*(j p:ℝ)*(q:ℝ) := by exact_mod_cast e
      have fr : (f p:ℝ)+1=(j p:ℝ) := by exact_mod_cast ef
      unfold x
      rw [er,←fr]
      field_simp [qR.ne']
      ring
    rw [t,one_div_mul_one_div]
  by_cases eq3 : q=3
  · have t : mass s P ≤ (1/(2*(q:ℝ)))*(∑ j ∈ range J,1/(x+(j:ℝ)+1)) := by
      unfold mass
      rw [mul_sum]
      apply sum_le_sum_of_injOn f inj (image_subset_iff.mpr fJ)
      · intro p hp; exact (eqterm p hp).le
      · intros; positivity
    have l : Real.log (x+J)-Real.log x ≤ Real.log (92/5) := by
      rw [←Real.log_div (by positivity) xp.ne']
      apply Real.log_le_log (by positivity)
      apply (div_le_iff₀ xp).mpr
      linarith
    have u := (all_slots xp J).trans (l.trans log_cap)
    have v := t.trans (mul_le_mul_of_nonneg_left u (by positivity : 0≤1/(2*(q:ℝ))))
    subst q
    norm_num at v ⊢
    linarith
  · obtain ⟨r,hr,avoid⟩ := omitted_residue b s q hq eq3
    have t : mass s P ≤ (1/(2*(q:ℝ)))*slots x r J := by
      unfold mass slots
      rw [mul_sum]
      apply sum_le_sum_of_injOn f inj (image_subset_iff.mpr fJ)
      · intro p hp
        obtain ⟨ran,pr,_⟩ := mem_filter.mp (mem_filter.mp hp).1
        have a := avoid p (j p) pr (mem_Icc.mp ran).1 (hj p hp).2.2
        have ep : f p+1=j p := by unfold f; have := (hj p hp).1; omega
        rw [ep,ite_eq_right a]
        exact (eqterm p hp).le
      · intros; split <;> positivity
    refine t.trans ((mul_le_mul_of_nonneg_left (slots_bound xp r J hr hJ scale) (by positivity)).trans ?_)
    simp only [eq3,ite_false,add_zero]
    exact le_of_eq (by ring)

theorem ledger18 {n s D : ℕ} {A : Finset ℕ} (G : Greedy true n A)
    (hs : s ≤ 1) (lo : 3 ≤ D) (hi : s+D < n) :
    mass 0 (sources n s D) ≤ 100 * (weight n A + mass s (distant18 n s D A) + 102) := by
  classical
  let P := sources n s D
  let Q := insert 3 P
  let R := distant18 n s D A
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
  have cover : mass s P ≤ mass s W + mass s R + ∑ q ∈ Q, mass s (fiber18 n s D A q) := by
    let w := fun p : ℕ => (1:ℝ) / ((s+p : ℕ):ℝ)
    have nn : ∀ p, 0 ≤ w p := by intro p; unfold w; positivity
    have rdef : R = P.filter (fun p => n-(s+p) ∉ A ∧ ∀ q ∈ Q, ¬ Near18 n s A q p) := rfl
    have fdef : ∀ q, fiber18 n s D A q = P.filter (Near18 n s A q) := fun _ => rfl
    unfold mass
    rw [rdef,show W = P.filter (fun p => n-(s+p) ∈ A) from rfl]
    simp_rw [fdef, sum_filter]
    rw [sum_comm (s := Q), ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro p _
    have z : 0 ≤ ∑ q ∈ Q, if Near18 n s A q p then w p else 0 :=
      sum_nonneg fun q _ => by split <;> simp [nn]
    by_cases a : n-(s+p) ∈ A
    · rw [ite_eq_left a]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by split <;> positivity)) z
    by_cases b : ∀ q ∈ Q, ¬ Near18 n s A q p
    · rw [ite_eq_left (show n-(s+p) ∉ A ∧ ∀ q ∈ Q, ¬ Near18 n s A q p from ⟨a,b⟩)]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by split <;> positivity)) z
    push Not at b
    obtain ⟨q,hq,t⟩ := b
    have u : w p ≤ ∑ r ∈ Q, if Near18 n s A r p then w p else 0 := by
      have v := single_le_sum (f := fun r => if Near18 n s A r p then w p else 0)
        (fun r _ => by split <;> simp [nn]) hq
      rwa [ite_eq_left t] at v
    exact le_add_of_nonneg_of_le (add_nonneg (by split <;> positivity) (by split <;> positivity)) u
  have bad3 : 3 ∉ P := fun h => by have := pos 3 h; omega
  have cost : (∑ q ∈ Q, mass s (fiber18 n s D A q)) ≤ 2 + 39/40 * mass 0 P := by
    unfold Q
    rw [sum_insert bad3]
    apply add_le_add
    · have t := fiber18_bound (s := s) (q := 3) (D := D) G
        (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,lo⟩,by decide⟩)
      exact t.trans (by norm_num)
    · unfold mass
      rw [mul_sum]
      apply sum_le_sum
      intro q hq
      have l := pos q hq
      have t := fiber18_bound (s := s) (q := q) (D := D) G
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
  change mass 0 P ≤ 100 * (weight n A + mass s R + 102)
  linarith

theorem far18_only {n s D p : ℕ} {A : Finset ℕ} (G : Greedy true n A)
    (hs : s ≤ 1) (even : 2 ∣ n-s) (hi : s+D < n) (h : p ∈ distant18 n s D A) :
    (∃ m ∈ insert n A, n-(s+p) < m ∧ ¬ Nat.Coprime (n-(s+p)) m) ∧
    ∀ m ∈ insert n A, n-(s+p) < m → ∀ q : ℕ, q.Prime → q ∣ m → q ∣ n-(s+p) →
      (q ∈ sources n s D ∨ q = 3) ∧ 14*q ≤ m-(n-(s+p)) ∧ 18*(n-m) < s+p := by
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
  have far : 7 ≤ j := by
    by_contra bad
    apply near q (mem_insert.mpr src.symm)
    refine ⟨m,hm,qm,j,jp,?_,Or.inl (by omega)⟩
    rw [show 2*j*q = 2*q*j by ring,← eq]
    unfold g
    omega
  have l := Nat.mul_le_mul_left (2*q) far
  have chron : 18*(n-m) < s+p := by
    by_contra! close
    apply near q (mem_insert.mpr src.symm)
    refine ⟨m,hm,qm,j,jp,?_,Or.inr close⟩
    rw [show 2*j*q=2*q*j by ring,←eq]
    unfold g
    omega
  exact ⟨src,by unfold g at eq; omega,chron⟩

theorem height_distant18_mass {n s D Y K : ℕ} {A P : Finset ℕ}
    (G : Greedy true n A) (hs : s ≤ 1) (lo : 3 ≤ D) (hi : s+D < n)
    (hy : 1 < Y)
    (hp : ∀ p ∈ P, p.Prime ∧ Y ≤ p ∧ 5 ≤ p ∧ p ≤ D)
    (height : n-s ≤ Y^K) :
    ((∑ p ∈ P, 1/(p:ℝ)) - (K:ℝ)/(Y:ℝ))/100 - weight n A - 102 ≤
      SixReturns.mass s (distant18 n s D A) := by
  classical
  have h := ExceptionPincer.height_holes (show 0 < n-s by omega) hy P
    (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) height
  have sub : P.filter (fun p => ¬ p ∣ n-s) ⊆ SixReturns.sources n s D := by
    intro p h
    obtain ⟨mem,nd⟩ := mem_filter.mp h
    obtain ⟨pr,_,l,u⟩ := hp p mem
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,u⟩,pr,nd⟩
  have b : (∑ p ∈ P.filter (fun p => ¬ p ∣ n-s), 1/(p:ℝ)) ≤
      SixReturns.mass 0 (SixReturns.sources n s D) := by
    unfold SixReturns.mass
    simp only [zero_add]
    exact sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
  have e := ledger18 G hs lo hi
  linarith [h.trans (b.trans e)]

theorem moving_pincer18 {n s D Y K : ℕ} {A : Finset ℕ}
    (G : Greedy true n A) (hs : s ≤ 1) (lo : 3 ≤ D) (hi : s+D < n)
    (hy : 5 ≤ Y) (height : n-s ≤ Y^K) :
    (∑ a ∈ Icc 1 D, 1/(a:ℝ))^2 ≤ 4*((Y:ℝ)+1) *
      Real.exp (400*(weight n A + SixReturns.mass s (distant18 n s D A) + 102)
        + 4*(K:ℝ)/(Y:ℝ)) := by
  let P := ((Icc 2 D).filter Nat.Prime).filter (fun p => Y < p)
  have pr : ∀ p ∈ P, p.Prime ∧ Y ≤ p ∧ 5 ≤ p ∧ p ≤ D := by
    intro p h
    obtain ⟨u,v⟩ := mem_filter.mp h
    obtain ⟨w,t⟩ := mem_filter.mp u
    exact ⟨t,v.le,hy.trans v.le,(mem_Icc.mp w).2⟩
  have l := height_distant18_mass (P := P) G hs lo hi (by omega) pr height
  have b : 4*∑ p ∈ P, 1/(p:ℝ) ≤
      400*(weight n A + SixReturns.mass s (distant18 n s D A) + 102)
        + 4*(K:ℝ)/(Y:ℝ) := by
    have key : 4*∑ p ∈ P, 1/(p:ℝ) =
        400*((∑ p ∈ P, 1/(p:ℝ)) - (K:ℝ)/(Y:ℝ))/100 + 4*(K:ℝ)/(Y:ℝ) := by ring
    rw [key]
    linarith [l]
  exact (ExceptionPincer.harmonic_band D Y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr b) (by positivity))

noncomputable def combinedMass18 (n : ℕ) (A : Finset ℕ) : ℝ :=
  weight n A + SixReturns.mass (n%2) (distant18 n (n%2) (n-n%2-1) A)

/-- Every sufficiently late endpoint pays arbitrarily much in either
selected mass or distant source mass. The centre is the even anchor
at that endpoint, and the cutoff is the whole allowed positive range. -/
theorem combined18_diverges :
    ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℕ, Greedy true n A →
      C < combinedMass18 n A := by
  intro C
  let E := Real.exp (400*(C+102)+4)
  have Epos : 0 < E := Real.exp_pos _
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k0,hk0⟩ := exists_nat_gt (8*E/(Real.log 2)^2+7)
  have k0big : (7:ℝ) < k0 := by
    have z : 0 ≤ 8*E/(Real.log 2)^2 := by positivity
    linarith
  have k0nat : 7 ≤ k0 := by exact_mod_cast k0big.le
  refine ⟨2^k0+2,?_⟩
  intro n hn A G
  let s := n%2
  let m := n-s
  let D := m-1
  let k := Nat.log 2 m
  let Y := k+6
  let K := k+1
  have hs : s ≤ 1 := by unfold s; omega
  have powpos : 0 < 2^k0 := by positivity
  have pm : 2^k0 ≤ m := by unfold m; omega
  have mpos : 0 < m := lt_of_lt_of_le powpos pm
  have kb : k0 ≤ k := Nat.le_log_of_pow_le (by decide) pm
  have k7 : 7 ≤ k := k0nat.trans kb
  have klo : 0 < k := by omega
  have dy : D+1=m := by unfold D; omega
  have lo : 3 ≤ D := by
    have p : 2^7 ≤ 2^k0 := Nat.pow_le_pow_right (by decide) k0nat
    have : 128 ≤ m := p.trans pm
    unfold D
    omega
  have hi : s+D<n := by unfold m D at *; omega
  have hy : 5 ≤ Y := by unfold Y; omega
  have hK : K ≤ Y := by unfold K Y; omega
  have height : n-s ≤ Y^K := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    change m < 2^K at h
    exact h.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Y) _)
  have harm : (k:ℝ)*Real.log 2 ≤ ∑ a ∈ Icc 1 D, 1/(a:ℝ) := by
    have hpow : 2^k ≤ m := Nat.pow_log_le_self 2 mpos.ne'
    have hlog : Real.log ((2^k : ℕ):ℝ) ≤ Real.log (m:ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hpow)
    push_cast at hlog
    rw [Real.log_pow] at hlog
    have hH := log_add_one_le_harmonic D
    rw [dy,harmonic_eq_sum_Icc] at hH
    push_cast at hH
    simpa only [one_div] using hlog.trans hH
  by_contra! fail
  change weight n A + SixReturns.mass s (distant18 n s D A) ≤ C at fail
  have p := moving_pincer18 G hs lo hi hy height
  have yR : 0 < (Y:ℝ) := by positivity
  have ratio : (K:ℝ)/(Y:ℝ) ≤ 1 := (div_le_one yR).mpr (by exact_mod_cast hK)
  have e : Real.exp (400*(weight n A +
      SixReturns.mass s (distant18 n s D A)+102)+4*(K:ℝ)/(Y:ℝ)) ≤ E := by
    unfold E
    apply Real.exp_le_exp.mpr
    rw [mul_div_assoc]
    linarith
  have main := p.trans (mul_le_mul_of_nonneg_left e (by positivity))
  have par : 4*((Y:ℝ)+1) ≤ 8*(k:ℝ) := by
    unfold Y
    push_cast
    have r : (7:ℝ) ≤ k := by exact_mod_cast k7
    linarith
  have bound := main.trans (mul_le_mul_of_nonneg_right par Epos.le)
  have kh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (k:ℝ)*Real.log 2) harm 2
  have kcancel : (k:ℝ)*(Real.log 2)^2 ≤ 8*E := by
    have q : 0 < (k:ℝ) := by exact_mod_cast klo
    apply (mul_le_mul_iff_right₀ q).mp
    nlinarith [kh.trans bound]
  have contrad : (k0:ℝ)*(Real.log 2)^2 ≤ 8*E :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast kb) (sq_nonneg _)).trans kcancel
  have z : 0 ≤ 8*E/(Real.log 2)^2 := by positivity
  have v : 8*E/(Real.log 2)^2 < (k0:ℝ) := by linarith
  exact (not_lt_of_ge contrad) ((div_lt_iff₀ (sq_pos_of_pos logpos)).mp v)


theorem distant18_subset (n s D : ℕ) (A : Finset ℕ) :
    distant18 n s D A ⊆ SixReturns.distant n s D A := by
  classical
  intro p hp
  obtain ⟨source,rej,nn⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨source,rej,?_⟩
  intro q hq h
  obtain ⟨m,hm,dm,j,hj,e⟩ := h
  exact nn q hq ⟨m,hm,dm,j,(mem_Icc.mp hj).1,e,Or.inl (mem_Icc.mp hj).2⟩


def centre (n : ℕ) : ℕ := n%2
def cutoff (n : ℕ) : ℕ := n-centre n-1
def heightK (n : ℕ) : ℕ := Nat.log 2 n+1

noncomputable def residual18 (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  distant18 n (centre n) (cutoff n) A \
    LargeLabel.largeProbes n (centre n) (cutoff n) (heightK n ^ 3) A

theorem residual18_growth (C M : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℕ, Greedy true n A →
      weight n A ≤ C → M < mass (centre n) (residual18 n A) := by
  classical
  obtain ⟨N,growth⟩ := combined18_diverges (M+C+2*(1+C))
  refine ⟨max N 2,?_⟩
  intro n hn A G cap
  let s := centre n
  let D := cutoff n
  let K := heightK n
  have n2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hi : s+D < n := by simp only [s,D,cutoff,centre]; omega
  have k1 : 1 ≤ K := by unfold K heightK; omega
  have height : n ≤ 2^K := (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  have q := LargeLabel.large_probe_decay G hi k1 height
  have kp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have coef : 2/(K:ℝ) ≤ 2 := by
    apply (div_le_iff₀ kp).mpr
    linarith [show (1:ℝ) ≤ K by exact_mod_cast k1]
  have Fnn : 0 ≤ weight n A := ProblemSpec.weight_nonneg n A
  have small : mass s (LargeLabel.largeProbes n s D (K^3) A) ≤ 2*(1+C) :=
    q.trans (mul_le_mul coef (by linarith : 1+weight n A ≤ 1+C)
      (by linarith) (by norm_num))
  have g := growth n ((le_max_left _ _).trans hn) A G
  change M+C+2*(1+C) < weight n A + mass s (distant18 n s D A) at g
  let P := distant18 n s D A
  let Q := LargeLabel.largeProbes n s D (K^3) A
  have split : mass s (residual18 n A) + mass s (P ∩ Q) = mass s P := by
    unfold residual18 mass
    change (∑ p ∈ P \ Q, 1/((s+p:ℕ):ℝ)) + ∑ p ∈ P ∩ Q, 1/((s+p:ℕ):ℝ) = _
    rw [←show ∑ p ∈ P \ (P ∩ Q), 1/((s+p:ℕ):ℝ) = ∑ p ∈ P \ Q, 1/((s+p:ℕ):ℝ) by
      congr 1
      ext p
      simp]
    exact sum_sdiff inter_subset_left
  have inter : mass s (P ∩ Q) ≤ mass s Q := by
    unfold mass
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; positivity)
  change M < mass s (residual18 n A)
  linarith

theorem residual18_blockers {n : ℕ} {A : Finset ℕ}
    (hn : 2 ≤ n) (G : Greedy true n A) {p : ℕ} (hp : p ∈ residual18 n A)
    {m q : ℕ} (hm : m ∈ insert n A) (ear : n-(centre n+p) < m)
    (hq : q.Prime) (qm : q∣m) (qp : q∣n-(centre n+p)) :
    14*q ≤ m-(n-(centre n+p)) ∧
    18*(n-m) < centre n+p ∧ q < heightK n ^ 3 * (n-m+1) := by
  classical
  let s := centre n
  let D := cutoff n
  let K := heightK n
  have hp' : p ∈ distant18 n s D A ∧
      p ∉ LargeLabel.largeProbes n s D (K^3) A := mem_sdiff.mp hp
  have hs : s ≤ 1 := by unfold s centre; omega
  have even : 2 ∣ n-s := by unfold s centre; omega
  have hi : s+D < n := by simp only [s,D,cutoff,centre]; omega
  have h := (far18_only G hs even hi hp'.1).2 m hm ear q hq qm qp
  refine ⟨h.2.1,h.2.2,?_⟩
  change q < K^3*(n-m+1)
  by_contra! nd
  have mn : m ≤ n := by
    rcases mem_insert.mp hm with e | ma
    · omega
    · exact (mem_Ico.mp (G.1.1 ma)).2.le
  have pu := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp'.1).1).1).2
  have qu : q ≤ s+D := by omega
  apply hp'.2
  unfold LargeLabel.largeProbes
  exact mem_biUnion.mpr ⟨m,hm,mem_biUnion.mpr
    ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,qu⟩,hq,qm,nd⟩,
      mem_filter.mpr ⟨distant18_subset n s D A hp'.1,ear,qp⟩⟩⟩

end Erdos460.Chronology
#print axioms Erdos460.Chronology.fiber18_bound
#print axioms Erdos460.Chronology.ledger18
#print axioms Erdos460.Chronology.far18_only
#print axioms Erdos460.Chronology.combined18_diverges
#print axioms Erdos460.Chronology.distant18_subset

#print axioms Erdos460.Chronology.residual18_growth
#print axioms Erdos460.Chronology.residual18_blockers
