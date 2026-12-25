module
public import ProblemSpec

@[expose] public section

open Finset
namespace Erdos460.IntermediateLoss

/-- Full harmonic cost through quotient J, before discarding any missing multiples. -/
noncomputable def rowCost (p J : ℕ) : ℝ :=
  ∑ i ∈ range J, 1 / ((i:ℝ)+1) / p

-- Use the quotient injection from IntermediateLoss.progression_cost
-- directly, with no rounding to a power of two.
private theorem harmonic_row {n p J : ℕ} (hp : 0 < p) (S : Finset ℕ)
    (ok : ∀ m ∈ S, m < n ∧ p ∣ m ∧ p ≤ n-m ∧ (n-m)/p ≤ J) :
    weight n S ≤ rowCost p J := by
  let f := fun m => (n-m)/p-1
  have bounds : ∀ m ∈ S, (f m+1)*p ≤ n-m ∧ n-m < (f m+1)*p+p := by
    intro m a
    have pos := Nat.div_pos (ok m a).2.2.1 hp
    have e := Nat.div_add_mod (n-m) p
    rw [mul_comm p] at e
    have := Nat.mod_lt (n-m) hp
    rw [show f m+1=(n-m)/p by unfold f; omega]
    omega
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro i a j b eq
    obtain ⟨li,di,_⟩ := ok i a
    obtain ⟨lj,dj,_⟩ := ok j b
    obtain ⟨u,v⟩ := bounds i a
    obtain ⟨s,t⟩ := bounds j b
    rw [eq] at u v
    rcases lt_trichotomy i j with l|l|l
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub dj di)
      omega
    · exact l
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub di dj)
      omega
  unfold rowCost weight
  apply sum_le_sum_of_injOn f inj
  · apply image_subset_iff.mpr
    intro m a
    have := (ok m a).2.2.2
    have pos := Nat.div_pos (ok m a).2.2.1 hp
    unfold f
    exact mem_range.mpr (by omega)
  · intro m a
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (bounds m a).1)
  · intros; positivity

/-- A parent t divides its budget among moduli p and quotient cutoffs j.
The coefficient is the credit given to each eligible child. -/
structure Plan where
  rows : ℕ → Finset (ℕ × ℕ)
  credit : ℕ → ℕ × ℕ → ℝ

def Plan.Valid (F : Plan) (n : ℕ) (U : Finset ℕ) : Prop :=
  ∀ t ∈ insert n U,
    (∀ r ∈ F.rows t, 0 < r.1 ∧ r.1 ∣ t ∧ 0 ≤ F.credit t r) ∧
    (∑ r ∈ F.rows t, F.credit t r * rowCost r.1 r.2) ≤
      1 / ((max 1 (n-t) : ℕ) : ℝ)

def reaches (n t : ℕ) (r : ℕ × ℕ) (m : ℕ) : Prop :=
  m < t ∧ r.1 ∣ m ∧ (n-m)/r.1 ≤ r.2

instance (n t : ℕ) (r : ℕ × ℕ) (m : ℕ) : Decidable (reaches n t r m) := by
  unfold reaches
  infer_instance

noncomputable def Plan.score (F : Plan) (n : ℕ) (U : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ t ∈ insert n U, ∑ r ∈ F.rows t, if reaches n t r m then F.credit t r else 0

/-- One budget per parent, even when multiple parents or moduli hit a child. -/
theorem pooled_cost {n : ℕ} {U : Finset ℕ} {F : Plan} (hu : U ⊆ Ico 1 n)
    (hf : F.Valid n U) (S : Finset ℕ) :
    (∑ m ∈ S, F.score n U m * (1 / ((n-m : ℕ) : ℝ))) ≤ 1 + weight n U := by
  unfold Plan.score
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ t ∈ insert n U, 1 / ((max 1 (n-t) : ℕ) : ℝ) := by
      apply sum_le_sum
      intro t ht
      rw [sum_comm]
      apply le_trans _ (hf t ht).2
      apply sum_le_sum
      intro r hr
      obtain ⟨hp,hd,hc⟩ := (hf t ht).1 r hr
      have top : t ≤ n := by
        rcases mem_insert.mp ht with e|a
        · exact e.le
        · exact (mem_Ico.mp (hu a)).2.le
      have b := harmonic_row (J := r.2) hp (S.filter (reaches n t r)) (by
        intro m hm
        obtain ⟨lt,d,q⟩ := (mem_filter.mp hm).2
        have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub hd d)
        exact ⟨by omega,d,by omega,q⟩)
      apply le_trans _ (mul_le_mul_of_nonneg_left b hc)
      unfold weight
      rw [mul_sum, sum_filter]
      exact le_of_eq (sum_congr rfl fun m _ => by split <;> simp)
    _ = _ := by
      have ne : n ∉ U := fun a => (lt_irrefl n) (mem_Ico.mp (hu a)).2
      rw [sum_insert ne,Nat.sub_self,max_eq_left (by decide : 0 ≤ 1),Nat.cast_one,div_one]
      congr 1
      unfold weight
      apply sum_congr rfl
      intro t ht
      have := (mem_Ico.mp (hu ht)).2
      rw [max_eq_right (by omega : 1 ≤ n-t)]

/-- The threshold need only hold on weighted average over nonroots. -/
theorem pooled_bound {n : ℕ} {U R : Finset ℕ} {F : Plan} (hu : U ⊆ Ico 1 n)
    (hf : F.Valid n U)
    (cover : 2 * weight n (U \ R) ≤
      ∑ m ∈ U \ R, F.score n U m * (1 / ((n-m : ℕ) : ℝ))) :
    weight n U ≤ 2 * weight n R + 1 := by
  have links := cover.trans (pooled_cost hu hf _)
  have sub : weight n (U ∩ R) ≤ weight n R := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intros; positivity
  have eq : weight n (U \ R) + weight n (U ∩ R) = weight n U := by
    unfold weight
    have diff : U \ R = U \ (U ∩ R) := by ext; simp
    rw [diff]
    exact sum_sdiff inter_subset_left
  linarith only [links,sub,eq]

theorem close_of_pool
    (supply : ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, ∃ U : Finset ℕ, U ⊆ Ico 1 n ∧
      C < weight n U ∧ ∃ F : Plan, F.Valid n U ∧
        2 * weight n (U \ roughSet n) ≤
          ∑ m ∈ U \ roughSet n, F.score n U m * (1 / ((n-m : ℕ) : ℝ)))
    (b : Bool) : ProblemSpec.RoughDiverges b ∧ ProblemSpec.FullDiverges b := by
  have yes : ProblemSpec.RoughDiverges b := by
    intro C
    obtain ⟨K,hK⟩ := supply (2*C+1)
    refine ⟨K,?_⟩
    intro n hn A G
    obtain ⟨U,hu,w,F,hf,c⟩ := hK n hn
    change C < weight n (roughSet n)
    linarith only [w,pooled_bound hu hf c]
  exact ⟨yes,ProblemSpec.full_yes_of_rough_yes b yes⟩

/-- Rejected marks may run a deficit. Only their total net credit matters. -/
theorem net_credit {n : ℕ} {U R : Finset ℕ} {F : Plan} (hu : U ⊆ Ico 1 n)
    (hf : F.Valid n U) :
    (∑ m ∈ U \ R, (F.score n U m - 1) * (1 / ((n-m : ℕ) : ℝ))) ≤
      1 + weight n (U ∩ R) := by
  have eq : weight n (U \ R) + weight n (U ∩ R) = weight n U := by
    unfold weight
    have diff : U \ R = U \ (U ∩ R) := by ext; simp
    rw [diff]
    exact sum_sdiff inter_subset_left
  simp only [sub_mul, one_mul, sum_sub_distrib]
  have h := pooled_cost hu hf (U \ R)
  rw [← eq] at h
  exact sub_le_iff_le_add.mpr (h.trans_eq (by unfold weight; ring))

theorem close_of_net_credit
    (supply : ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, ∃ U : Finset ℕ, U ⊆ Ico 1 n ∧
      ∃ F : Plan, F.Valid n U ∧ C <
        ∑ m ∈ U \ roughSet n, (F.score n U m - 1) * (1 / ((n-m : ℕ) : ℝ)))
    (b : Bool) : ProblemSpec.RoughDiverges b ∧ ProblemSpec.FullDiverges b := by
  have yes : ProblemSpec.RoughDiverges b := by
    intro C
    obtain ⟨K,hK⟩ := supply (1+C)
    refine ⟨K,?_⟩
    intro n hn A G
    obtain ⟨U,hu,F,hf,c⟩ := hK n hn
    have sub : weight n (U ∩ roughSet n) ≤ weight n (roughSet n) := by
      apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      intros; positivity
    change C < weight n (roughSet n)
    linarith only [sub,c,net_credit (R := roughSet n) hu hf]
  exact ⟨yes,ProblemSpec.full_yes_of_rough_yes b yes⟩

private noncomputable def small : Plan where
  rows t := if t = 10 then {(2,2)} else if t = 9 then {(3,1)} else ∅
  credit t _ := if t = 10 then 4/3 else 3/2

example : small.Valid 11 {6,9,10} := by
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> norm_num [small,rowCost,Finset.sum_range_succ]

example : small.score 11 {6,9,10} 6 = 17/6 ∧
    small.score 11 {6,9} 6 < 2 ∧ small.score 11 {6,10} 6 < 2 := by
  norm_num [Plan.score, small, reaches, filter_singleton]

/-- Fixed positive nonroot weight along a progression. Thus the uniform
vanishing phenomenon for large single links cannot extend to pooling. -/
theorem persistent_pool (k : ℕ) (hk : 0 < k) :
    let n := 6*k+5
    ∃ (U : Finset ℕ) (F : Plan), U ⊆ Ico 1 n ∧ F.Valid n U ∧
      U \ roughSet n = {6*k} ∧ F.score n U (6*k) = 17/6 ∧
      weight n (U \ roughSet n) = 1/5 := by
  classical
  let m := 6*k
  let a := m+4
  let b := m+3
  let n := m+5
  let F : Plan := ⟨fun t => if t = a then {(2,2)} else if t = b then {(3,1)} else ∅,
    fun t _ => if t = a then 4/3 else 3/2⟩
  have hm : 0 < m := by unfold m; omega
  have ha : 2 ∣ a := by unfold a m; omega
  have hb : 3 ∣ b := by unfold b m; omega
  have da : n-a = 1 := by omega
  have db : n-b = 2 := by omega
  have dm : n-m = 5 := by omega
  have ab : a ≠ b := by omega
  have ba := Ne.symm ab
  have ma : m ≠ a := by omega
  have mb : m ≠ b := by omega
  have na : n ≠ a := by omega
  have nb : n ≠ b := by omega
  have nm : n ≠ m := by omega
  have ra : a ∈ roughSet n := by
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by omega,by omega⟩,Or.inr ?_⟩
    intro p hp _
    have := hp.two_le
    omega
  have rb : b ∈ roughSet n := by
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by omega,by omega⟩,Or.inr ?_⟩
    intro p hp hd
    have := hp.two_le
    by_contra! h
    have e : p = 2 := by omega
    rw [e] at hd
    unfold b m at hd
    omega
  have rm : m ∉ roughSet n := by
    intro h
    have r := (mem_filter.mp h).2
    rcases r with e|r
    · unfold m at e; omega
    · have := r 2 Nat.prime_two (by unfold m; omega)
      omega
  have diff : ({m,b,a} : Finset ℕ) \ roughSet n = {m} := by
    ext x
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind
  refine ⟨{m,b,a},F,?_,?_,diff,?_,?_⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    apply mem_Ico.mpr
    change 1 ≤ x ∧ x < n
    omega
  · change F.Valid n _
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;>
      norm_num [rowCost,Finset.sum_range_succ,F,ba,ma,mb,na,nb,ha,hb,da,db,dm]
  · change F.score n {m,b,a} m = _
    have r : reaches n a (2,2) m := by
      refine ⟨by omega,by change 2 ∣ m; unfold m; omega,?_⟩
      rw [dm]; decide
    have s : reaches n b (3,1) m := by
      refine ⟨by omega,by change 3 ∣ m; unfold m; omega,?_⟩
      rw [dm]; decide
    norm_num [Plan.score,F,ba,ma,mb,na,nb,nm,r,s,filter_singleton]
  · change weight n ({m,b,a} \ roughSet n) = _
    rw [diff]
    norm_num [weight,dm]


/-- Use only composite rough parents. Each sends its whole budget to the
next multiple of its largest proper divisor. The children are distinct. The
total lost credit and the cost of all distinct children are at most two. -/
theorem composite_recovery {n : ℕ} (A : Finset ℕ) (sub : A ⊆ roughSet n)
    (comp : ∀ t ∈ A, 1 < t ∧ ¬ t.Prime) :
    ∃ (S : Finset ℕ) (F : Plan), S ⊆ Ico 1 n ∧ S.card = A.card ∧
      (∀ m ∈ S, n < (n-m)^2) ∧
      (∀ b G, Greedy b n G → Disjoint S G) ∧
      F.Valid n (A ∪ S) ∧ weight n S ≤ 1 ∧
      weight n A = 2 * weight n S + ∑ m ∈ S, (F.score n (A ∪ S) m - 1) * (1 / ((n-m : ℕ) : ℝ)) := by
  classical
  let P := fun t : ℕ => t / t.minFac
  let f := fun t : ℕ => t - P t
  let S := A.image f
  let F : Plan := ⟨fun t => if t ∈ A then {(P t,1)} else ∅,
    fun t _ => (P t : ℝ) / ((n-t : ℕ) : ℝ)⟩
  have data : ∀ t ∈ A, t < n ∧ n-t < P t ∧ 1 < P t ∧ P t ∣ t ∧
      0 < f t ∧ f t < t ∧ P t ∣ f t ∧ n-f t = n-t + P t := by
    intro t a
    obtain ⟨ht,np⟩ := comp t a
    have lt := (mem_Ico.mp (mem_filter.mp (sub a)).1).2
    have r : Rough t (n-t) := (mem_filter.mp (sub a)).2
    have pr := Nat.minFac_prime (by omega : t ≠ 1)
    have le : t.minFac ≤ P t := Nat.minFac_le_div (by omega) np
    have d : n-t < P t := (r.resolve_left (by omega) _ pr (Nat.minFac_dvd t)).trans_le le
    have big := pr.two_le
    have e : t = P t * t.minFac := (Nat.div_mul_cancel (Nat.minFac_dvd t)).symm
    have dv : P t ∣ t := ⟨_,e⟩
    have small : P t < t := by
      have := Nat.mul_le_mul_left (P t) big
      omega
    refine ⟨lt,d,by omega,dv,?_,?_,Nat.dvd_sub dv (dvd_refl _),?_⟩ <;> unfold f <;> omega
  have sqP : ∀ t ∈ A, t ≤ P t ^ 2 := by
    intro t a
    have ht := comp t a
    rw [pow_two]
    exact (Nat.div_mul_cancel (Nat.minFac_dvd t)).symm.le.trans
      (Nat.mul_le_mul_left _ (Nat.minFac_le_div (by omega) ht.2))
  have far : ∀ m ∈ S, n < (n-m)^2 := by
    intro m h
    obtain ⟨t,a,rfl⟩ := mem_image.mp h
    obtain ⟨lt,_,hp,_,_,_,_,e⟩ := data t a
    rw [e]
    have pos : 0 < n-t := by omega
    have split : n = t + (n-t) := by omega
    nlinarith [sqP t a, Nat.mul_pos pos (show 0 < P t by omega)]
  have inj : Set.InjOn f (A : Set ℕ) := by
    intro t ht u hu eq
    by_contra ne
    obtain ⟨G,g⟩ := greedy_exists true n
    have co := g.1.2 (rough_forced g (sub ht)) (rough_forced g (sub hu)) ne
    obtain ⟨_,_,_,dt,pos,lt,mt,_⟩ := data t ht
    obtain ⟨_,_,_,du,_,lu,mu,_⟩ := data u hu
    have cp : Nat.Coprime (P t) (P u) := (co.of_dvd_left dt).of_dvd_right du
    rw [← eq] at mu lu
    have bound := Nat.le_of_dvd pos (cp.mul_dvd_of_dvd_of_dvd mt mu)
    rcases le_total (P t) (P u) with h|h
    · have s := sqP t ht
      rw [pow_two] at s
      exact (not_lt_of_ge (s.trans ((Nat.mul_le_mul_left _ h).trans bound))) lt
    · have s := sqP u hu
      rw [pow_two] at s
      exact (not_lt_of_ge (s.trans ((Nat.mul_le_mul_right _ h).trans bound))) lu
  have rejected : ∀ b G, Greedy b n G → Disjoint S G := by
    intro b G g
    apply disjoint_left.mpr
    intro m hm mg
    obtain ⟨t,a,rfl⟩ := mem_image.mp hm
    obtain ⟨_,_,hp,d,_,lt,u,_⟩ := data t a
    have q := Nat.minFac_dvd (P t)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨_,Nat.minFac_prime (by omega : P t ≠ 1),q.trans u,q.trans d⟩)
      (g.1.2 mg (rough_forced g (sub a)) lt.ne)
  have sv : S ⊆ Ico 1 n := by
    intro m hm
    obtain ⟨t,a,rfl⟩ := mem_image.mp hm
    obtain ⟨lt,_,_,_,pos,l,_⟩ := data t a
    exact mem_Ico.mpr ⟨pos,l.trans lt⟩
  have valid : F.Valid n (A ∪ S) := by
    intro t _
    by_cases a : t ∈ A
    · obtain ⟨lt,_,hp,d,_⟩ := data t a
      have u : (0:ℝ) < P t := by exact_mod_cast (show 0 < P t by omega)
      have v : (0:ℝ) < ((n-t:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt lt
      simp only [F,ite_eq_left a,mem_singleton,sum_singleton,max_eq_right (show 1 ≤ n-t by omega)]
      constructor
      · rintro r rfl
        exact ⟨by change 0 < P t; omega,d,by positivity⟩
      · simp [rowCost]
        field_simp
        norm_num
    · simp only [F,ite_eq_right a,notMem_empty,false_implies,forall_const,sum_empty,true_and]
      positivity
  have size : ∀ t ∈ A, A.card ≤ P t := by
    intro t a
    have incl : A ⊆ Ico (n-P t) n := by
      intro u h
      obtain ⟨l,d,_,_,_,_,_,_⟩ := data u h
      apply mem_Ico.mpr
      refine ⟨?_,l⟩
      by_cases tu : t ≤ u
      · have := (data t a).2.1
        omega
      have sq : (n-u)^2 ≤ u := by
        have r : Rough u (n-u) := (mem_filter.mp (sub h)).2
        have hc := comp u h
        have z := r.resolve_left (by omega) _ (Nat.minFac_prime (by omega : u ≠ 1)) (Nat.minFac_dvd u)
        exact (Nat.pow_le_pow_left z.le 2).trans (Nat.minFac_sq_le_self (by omega) hc.2)
      have ts := sqP t a
      by_contra bad
      have := Nat.pow_le_pow_left (show P t ≤ n-u by omega) 2
      omega
    have := card_le_card incl
    rw [Nat.card_Ico] at this
    omega
  have low : ∀ m ∈ S, A.card ≤ n-m := by
    intro m h
    obtain ⟨t,a,rfl⟩ := mem_image.mp h
    have := size t a
    have e := (data t a).2.2.2.2.2.2.2
    omega
  have cap (T : Finset ℕ) (w : ℕ → ℕ) (c : T.card ≤ A.card)
      (h : ∀ t ∈ T, A.card ≤ w t) : (∑ t ∈ T, 1 / (w t : ℝ)) ≤ 1 := by
    rcases A.eq_empty_or_nonempty with e|ne
    · simp [e] at c
      simp [c]
    have pos : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
    calc
      _ ≤ ∑ _t ∈ T, 1 / (A.card:ℝ) := sum_le_sum fun t a =>
        one_div_le_one_div_of_le pos (Nat.cast_le.mpr (h t a))
      _ ≤ 1 := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ pos,mul_one,one_mul]
        exact_mod_cast c
  have sw : weight n S ≤ 1 := cap S (fun m => n-m) card_image_le low
  refine ⟨S,F,sv,card_image_iff.mpr inj,far,rejected,valid,sw,?_⟩
  have miss : weight n S = ∑ t ∈ A, 1 / ((n-f t : ℕ) : ℝ) := by
    unfold weight S
    rw [sum_image inj]
  have gain : weight n A - (∑ t ∈ A, 1 / ((n-f t : ℕ) : ℝ)) =
      ∑ m ∈ S, F.score n (A ∪ S) m * (1 / ((n-m:ℕ):ℝ)) := by
    unfold weight Plan.score
    simp only [sum_mul]
    rw [← sum_sub_distrib,sum_comm]
    apply Eq.trans _ (sum_subset
      (show A ⊆ insert n (A ∪ S) from fun t a => mem_insert_of_mem (mem_union_left _ a)) ?_)
    · apply sum_congr rfl
      intro t a
      obtain ⟨lt,d,hp,_,_,l,dv,e⟩ := data t a
      have hit : reaches n t (P t,1) (f t) := by
        refine ⟨l,dv,?_⟩
        change (n-f t)/P t ≤ 1
        rw [e,Nat.add_div_right _ (by omega : 0 < P t),Nat.div_eq_of_lt d]
      simp only [F,ite_eq_left a,sum_singleton]
      rw [sum_eq_single_of_mem (f t) (mem_image_of_mem f a) (by
        intro m _ ne
        rw [ite_eq_right,zero_mul]
        rintro ⟨ml,md,mq⟩
        change P t ∣ m at md
        change (n-m)/P t ≤ 1 at mq
        have top := (Nat.div_lt_iff_lt_mul (by omega : 0 < P t)).mp
          (show (n-m)/P t < 2 by omega)
        have td := (data t a).2.2.2.1
        have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt ml) (Nat.dvd_sub td md)
        have smaller : m < f t := by unfold f at ne ⊢; omega
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt smaller) (Nat.dvd_sub dv md)
        omega)]
      rw [ite_eq_left hit,e,Nat.cast_add]
      have v : (0:ℝ) < ((n-t:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt lt
      field_simp
      ring
    · intro t _ h
      simp [F,h]
  simp only [sub_mul,one_mul,sum_sub_distrib]
  rw [← miss] at gain
  unfold weight at gain ⊢
  linarith only [gain]

/-- The unit and prime terms are kept directly. The composite part is
recovered to within two by net credit on a set of actual rejections of
weight at most one. All quantities refer to the same endpoint. -/
noncomputable def directTerms (n : ℕ) : Finset ℕ :=
  (roughSet n).filter fun t => t = 1 ∨ t.Prime

/-- The strict far side of the square-root cutoff suffices for every
charged rejection. The parents in U outside S are still required to be
rough composites. This equivalence supplies no eventual lower bound. -/
theorem rejected_iff (b : Bool) :
    ProblemSpec.RoughDiverges b ↔
      ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, ∃ (U : Finset ℕ) (F : Plan),
        U ⊆ Ico 1 n ∧ F.Valid n U ∧
        let S := U \ (roughSet n \ directTerms n)
        weight n S ≤ 1 ∧ (∀ m ∈ S, n < (n-m)^2) ∧ (∀ c G, Greedy c n G → Disjoint S G) ∧
        C < weight n (directTerms n) +
          ∑ m ∈ S, (F.score n U m - 1) * (1 / ((n-m : ℕ) : ℝ)) := by
  classical
  have direct (n : ℕ) : directTerms n ⊆ roughSet n := filter_subset _ _
  have splitW (n : ℕ) :
      weight n (roughSet n \ directTerms n) + weight n (directTerms n) = weight n (roughSet n) :=
    sum_sdiff (direct n)
  constructor
  · intro yes C
    obtain ⟨K,hK⟩ := yes (C+2)
    refine ⟨K,?_⟩
    intro n hn
    obtain ⟨G,g⟩ := greedy_exists b n
    have big : C+2 < weight n (roughSet n) := hK n hn G g
    let A := roughSet n \ directTerms n
    have sub : A ⊆ roughSet n := sdiff_subset
    have av : A ⊆ Ico 1 n := fun _ a => (mem_filter.mp (sub a)).1
    have comp : ∀ t ∈ A, 1 < t ∧ ¬ t.Prime := by
      intro t a
      have pos := (mem_Ico.mp (av a)).1
      have bad : ¬ (t = 1 ∨ t.Prime) := fun h =>
        (mem_sdiff.mp a).2 (mem_filter.mpr ⟨sub a,h⟩)
      exact ⟨by by_contra! e; exact bad (.inl (by omega)),fun p => bad (.inr p)⟩
    obtain ⟨S,F,sv,_,far,rej,hf,w,recov⟩ := composite_recovery A sub comp
    refine ⟨A ∪ S,F,union_subset av sv,hf,?_⟩
    have eq : (A ∪ S) \ A = S := by
      ext m
      simp only [mem_sdiff,mem_union]
      exact ⟨fun z => z.1.resolve_left z.2,fun s =>
        ⟨Or.inr s, fun a => disjoint_left.mp (rej b G g) s (rough_forced g (sub a))⟩⟩
    dsimp only
    unfold A at eq
    rw [eq]
    refine ⟨w,far,rej,?_⟩
    have sp : weight n A + weight n (directTerms n) = weight n (roughSet n) := splitW n
    unfold A at sp recov
    linarith only [sp,big,w,recov]
  · intro yes C
    obtain ⟨K,hK⟩ := yes (C+1)
    refine ⟨K,?_⟩
    intro n hn G g
    obtain ⟨U,F,hu,hf,_,_,_,big⟩ := hK n hn
    let A := roughSet n \ directTerms n
    have bound := net_credit (R := A) hu hf
    have sub : weight n (U ∩ A) ≤ weight n A := by
      apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      intros; positivity
    change C < weight n (roughSet n)
    unfold A at bound sub
    linarith only [big,bound,sub,splitW n]

/-- A collision in the least-prime-step variant. At n = 218
both parents are rough composites, yet both would send credit to 210. -/
example : Rough 215 (218-215) ∧ Rough 217 (218-217) ∧
    ¬ Nat.Prime 215 ∧ ¬ Nat.Prime 217 ∧
    215 - Nat.minFac 215 = 210 ∧ 217 - Nat.minFac 217 = 210 ∧
    215 - 215 / Nat.minFac 215 ≠ 217 - 217 / Nat.minFac 217 := by
  have r : Rough 215 (218-215) := by
    right
    intro p hp hd
    have := Nat.minFac_le_of_dvd hp.two_le hd
    have e : Nat.minFac 215 = 5 := by norm_num
    omega
  have s : Rough 217 (218-217) := by
    right
    intro p hp _
    have := hp.two_le
    omega
  exact ⟨r,s,by norm_num⟩

end Erdos460.IntermediateLoss
#print axioms Erdos460.IntermediateLoss.pooled_cost
#print axioms Erdos460.IntermediateLoss.pooled_bound
#print axioms Erdos460.IntermediateLoss.close_of_pool
#print axioms Erdos460.IntermediateLoss.net_credit
#print axioms Erdos460.IntermediateLoss.close_of_net_credit
#print axioms Erdos460.IntermediateLoss.persistent_pool
#print axioms Erdos460.IntermediateLoss.composite_recovery
#print axioms Erdos460.IntermediateLoss.rejected_iff
