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

end Erdos460.IntermediateLoss
#print axioms Erdos460.IntermediateLoss.pooled_cost
#print axioms Erdos460.IntermediateLoss.pooled_bound
#print axioms Erdos460.IntermediateLoss.close_of_pool
#print axioms Erdos460.IntermediateLoss.net_credit
#print axioms Erdos460.IntermediateLoss.close_of_net_credit
#print axioms Erdos460.IntermediateLoss.persistent_pool
