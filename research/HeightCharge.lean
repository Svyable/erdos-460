import research.ReturnSupply

open Finset
namespace Erdos460.HeightCharge
open ProblemSpec SixReturns

/-- A collision which can be paid for even if every later multiple occurs.
The parameter B scales the owner's reciprocal budget by 1/B. -/
def Cheap (B : ℝ) (n m q : ℕ) : Prop :=
  B * (harmonic (m/q) : ℝ) * m.primeFactors.card * ((n-m:ℕ) + (1:ℝ)) ≤ q

def Paid (B : ℝ) (n : ℕ) (M : Finset ℕ) (x : ℕ) : Prop :=
  ∃ m ∈ M, x < m ∧ ∃ q ∈ m.primeFactors, q ∣ x ∧ Cheap B n m q

/-- Only collisions against the given marks M count. -/
noncomputable def remaining (B : ℝ) (n : ℕ) (M : Finset ℕ) :=
  open Classical in (Ico 1 n).filter fun x =>
    ∀ m ∈ M, x < m → ∀ q ∈ m.primeFactors, q ∣ x → Cheap B n m q

noncomputable def budget (n : ℕ) (M : Finset ℕ) : ℝ :=
  ∑ m ∈ M, 1 / ((n-m:ℕ) + (1:ℝ))

private theorem cover {S T : Finset ℕ} {R : ℕ → ℕ → Prop}
    [∀ i, DecidablePred (R i)] (n : ℕ)
    (h : ∀ x ∈ S, ∃ i ∈ T, R i x) :
    weight n S ≤ ∑ i ∈ T, weight n (S.filter (R i)) := by
  unfold weight
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  obtain ⟨i,hi,u⟩ := h x hx
  have z := single_le_sum (f := fun j => if R j x then (1:ℝ)/((n-x:ℕ):ℝ) else 0)
    (fun j _ => by split <;> positivity) hi
  rwa [ite_eq_left u] at z

/-- Sum every return of q once, including returns after the probe window. -/
theorem progression {m n q : ℕ} (mn : m ≤ n) (hq : 0 < q) (d : q ∣ m)
    {S : Finset ℕ} (h : ∀ x ∈ S, x < m ∧ q ∣ x) :
    weight n S ≤ (harmonic (m/q) : ℝ) / q := by
  let f := fun x : ℕ => (m-x)/q
  have eq : ∀ x ∈ S, q*f x = m-x :=
    fun x hx => Nat.mul_div_cancel' (Nat.dvd_sub d (h x hx).2)
  have map : ∀ x ∈ S, f x ∈ Icc 1 (m/q) := by
    intro x hx
    refine mem_Icc.mpr ⟨?_,Nat.div_le_div_right (Nat.sub_le _ _)⟩
    have e := eq x hx
    have := (h x hx).1
    by_contra! bad
    rw [show f x = 0 by omega,mul_zero] at e
    omega
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro i hi j hj e
    have u := eq i hi
    rw [e,eq j hj] at u
    have := (h i hi).1
    have := (h j hj).1
    omega
  rw [harmonic_eq_sum_Icc,Rat.cast_sum,sum_div]
  unfold weight
  apply sum_le_sum_of_injOn f inj (image_subset_iff.mpr map)
  · intro x hx
    have fx := (mem_Icc.mp (map x hx)).1
    rw [Rat.cast_inv,Rat.cast_natCast,← one_div,div_div]
    have l : f x * q ≤ n-x := by rw [mul_comm,eq x hx]; omega
    have pos : 0 < f x := by omega
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast l)
  · intro i _ _
    rw [Rat.cast_inv,Rat.cast_natCast]
    positivity

/-- All cheap incidences at a single endpoint, with no separation,
uniqueness or sparsity assumption on the marks. -/
theorem charge {n : ℕ} {B : ℝ} (hb : 0 < B) {M S : Finset ℕ}
    (hm : ∀ m ∈ M, m ≤ n) (hs : ∀ x ∈ S, Paid B n M x) :
    B * weight n S ≤ budget n M := by
  classical
  let R := fun m x : ℕ => x < m ∧ ∃ q ∈ m.primeFactors, q ∣ x ∧ Cheap B n m q
  apply (mul_le_mul_of_nonneg_left (cover (R := R) n hs) hb.le).trans
  rw [mul_sum]
  unfold budget
  apply sum_le_sum
  intro m h
  let T := S.filter (R m)
  let Q := m.primeFactors
  let U := fun q x : ℕ => q ∣ x ∧ Cheap B n m q
  have a : ∀ x ∈ T, ∃ q ∈ Q, U q x := fun _ hx => (mem_filter.mp hx).2.2
  apply (mul_le_mul_of_nonneg_left (cover (R := U) n a) hb.le).trans
  rw [mul_sum]
  let w : ℝ := (n-m:ℕ) + (1:ℝ)
  have wp : 0 < w := by unfold w; positivity
  calc
    _ ≤ ∑ _q ∈ Q, (1:ℝ) / (Q.card * w) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hq
      have cp : 0 < (Q.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨q,hq⟩
      by_cases e : (T.filter (U q)).Nonempty
      · obtain ⟨x,hx⟩ := e
        have c : B * (harmonic (m/q) : ℝ) * Q.card * w ≤ q := (mem_filter.mp hx).2.2
        have p := progression (hm m h) pr.pos d (S := T.filter (U q)) (by
          intro y hy
          obtain ⟨t,u⟩ := mem_filter.mp hy
          exact ⟨(mem_filter.mp t).2.1,u.1⟩)
        apply (mul_le_mul_of_nonneg_left p hb.le).trans
        have qp : 0 < (q:ℝ) := by exact_mod_cast pr.pos
        rw [← mul_div_assoc, div_le_div_iff₀ qp (by positivity),one_mul,← mul_assoc]
        exact c
      · rw [not_nonempty_iff_eq_empty.mp e,weight,sum_empty,mul_zero]
        positivity
    _ ≤ 1 / w := by
      rw [sum_const,nsmul_eq_mul]
      by_cases e : Q.card = 0
      · rw [e,Nat.cast_zero,zero_mul]; positivity
      have cp : 0 < (Q.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero e
      exact le_of_eq (by field_simp)

/-- Prime product constraint governing the adaptive threshold. -/
theorem height {m n : ℕ} (hp : 0 < m) (mn : m ≤ n) :
    m.primeFactors.card ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    _ = ∏ _q ∈ m.primeFactors, (2:ℕ) := by simp
    _ ≤ ∏ q ∈ m.primeFactors, q :=
      prod_le_prod (fun _ h => (Nat.mem_primeFactors.mp h).1.two_le)
    _ ≤ m := Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd _)
    _ ≤ n := mn

private theorem cut {n : ℕ} {S T : Finset ℕ} (sub : T ⊆ S) :
    weight n S = weight n (S \ T) + weight n T := by
  unfold weight
  exact (sum_sdiff sub).symm

private theorem greedy_budget {n : ℕ} {A : Finset ℕ} (G : Greedy true n A) :
    budget n (insert n A) ≤ 1 + weight n A := by
  have e : n ∉ A := fun h => (lt_irrefl n) (mem_Ico.mp (G.1.1 h)).2
  unfold budget weight
  rw [sum_insert e,Nat.sub_self,Nat.cast_zero,zero_add,div_one]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro m hm
  have u := (mem_Ico.mp (G.1.1 hm)).2
  exact one_div_le_one_div_of_le (by exact_mod_cast Nat.sub_pos_of_lt u) (by linarith)

/-- Remove cheap labels after running the actual greedy scan. -/
theorem full_bounds {n : ℕ} {A : Finset ℕ} (G : Greedy true n A) :
    let W := weight n (remaining 1 n (insert n A))
    weight n A ≤ W ∧ W ≤ 1 + 2 * weight n A := by
  classical
  let M := insert n A
  let S := remaining 1 n M
  have sub : A ⊆ S := by
    intro x hx
    refine mem_filter.mpr ⟨G.1.1 hx,?_⟩
    intro m hm lt q hq d
    obtain ⟨pr,dm,_⟩ := Nat.mem_primeFactors.mp hq
    have bad := Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,pr,d,dm⟩
    exfalso
    rcases mem_insert.mp hm with rfl | h
    · exact bad (G.2.1 x hx rfl)
    · exact bad (G.1.2 hx h lt.ne)
  have paid : ∀ x ∈ S \ A, Paid 1 n M x := by
    intro x hx
    obtain ⟨u,r⟩ := mem_sdiff.mp hx
    obtain ⟨ran,c⟩ := mem_filter.mp u
    have f : ∀ m ∈ M, x < m → ¬ Nat.Coprime x m → Paid 1 n M x := by
      intro m hm l bad
      obtain ⟨q,pr,d,dm⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
      have hq := Nat.mem_primeFactors.mpr ⟨pr,dm,by omega⟩
      exact ⟨m,hm,l,q,hq,d,c m hm l q hq d⟩
    by_contra no
    exact r (G.2.2 x ran (fun _ => Classical.byContradiction fun h =>
      no (f n (mem_insert_self _ _) (mem_Ico.mp ran).2 h))
      (fun m h l => Classical.byContradiction fun b => no (f m (mem_insert_of_mem h) l b)))
  have a := charge (by norm_num : (0:ℝ)<1) (M := M) (n := n) (by
    intro m hm
    rcases mem_insert.mp hm with e | h
    · omega
    · exact (mem_Ico.mp (G.1.1 h)).2.le) paid
  have b : budget n M ≤ 1 + weight n A := greedy_budget G
  change weight n A ≤ weight n S ∧ weight n S ≤ _
  have p : 0 ≤ weight n (S \ A) := by unfold weight; positivity
  rw [cut sub]
  constructor <;> linarith

/-- All potential earlier marks, independent of the greedy convention. -/
noncomputable def scale (n : ℕ) : ℝ := 1 + budget n (Icc 1 n)

theorem rough_bounds (n : ℕ) :
    let W := weight n (remaining (scale n) n (Icc 1 n))
    forcedWeight n ≤ W ∧ W ≤ 1 + forcedWeight n := by
  classical
  let M := Icc 1 n
  let S := remaining (scale n) n M
  have sub : roughSet n ⊆ S := by
    intro x hx
    obtain ⟨ran,r⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨ran,?_⟩
    intro m hm l q hq d
    have u := (mem_Icc.mp hm).2
    obtain ⟨pr,dm,_⟩ := Nat.mem_primeFactors.mp hq
    have t := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub dm d)
    rcases r with e | h
    · rw [e] at d; exact False.elim (pr.not_dvd_one d)
    · have := h q pr d
      omega
  have paid : ∀ x ∈ S \ roughSet n, Paid (scale n) n M x := by
    intro x hx
    obtain ⟨u,r⟩ := mem_sdiff.mp hx
    obtain ⟨ran,c⟩ := mem_filter.mp u
    by_contra no
    apply r
    refine mem_filter.mpr ⟨ran,Or.inr ?_⟩
    intro q hq d
    by_contra bad
    have := mem_Ico.mp ran
    have := hq.pos
    have m : x+q ∈ M := mem_Icc.mpr (by omega)
    have h := Nat.mem_primeFactors.mpr ⟨hq,dvd_add d (dvd_refl q),by omega⟩
    exact no ⟨x+q,m,by omega,q,h,d,c _ m (by omega) q h d⟩
  have bp : 0 ≤ budget n M := by unfold budget; positivity
  have eq : scale n = 1 + budget n M := rfl
  have sp : 0 < scale n := by linarith
  have a := charge sp (fun _ h => (mem_Icc.mp h).2) paid
  have u : weight n (S \ roughSet n) ≤ 1 := by
    apply le_of_mul_le_mul_left _ sp
    linarith
  have p : 0 ≤ weight n (S \ roughSet n) := by unfold weight; positivity
  change weight n (roughSet n) ≤ weight n S ∧ weight n S ≤ 1 + weight n (roughSet n)
  rw [cut sub]
  constructor <;> linarith

theorem full_iff :
    FullDiverges true ↔ Diverges true
      (fun n A => weight n (remaining 1 n (insert n A))) := by
  constructor
  · intro h C
    obtain ⟨N,f⟩ := h C
    exact ⟨N,fun n hn A G => (f n hn A G).trans_le (full_bounds G).1⟩
  · intro h C
    obtain ⟨N,f⟩ := h (1+2*C)
    refine ⟨N,fun n hn A G => ?_⟩
    have := (f n hn A G).trans_le (full_bounds G).2
    linarith

theorem rough_iff (b : Bool) :
    RoughDiverges b ↔ Diverges b
      (fun n _ => weight n (remaining (scale n) n (Icc 1 n))) := by
  constructor
  · intro h C
    obtain ⟨N,f⟩ := h C
    exact ⟨N,fun n hn A G => (f n hn A G).trans_le (rough_bounds n).1⟩
  · intro h C
    obtain ⟨N,f⟩ := h (1+C)
    refine ⟨N,fun n hn A G => ?_⟩
    have := (f n hn A G).trans_le (rough_bounds n).2
    exact lt_of_add_lt_add_left this

/-- No blocker of these distant probes is payable by the height estimate. -/
noncomputable def residual (short : Bool) (n s D : ℕ) (A : Finset ℕ) :=
  open Classical in (outside short n s D A).filter fun p =>
    ¬ Paid 1 n (insert n A) (n-(s+p))

theorem residual_charge (short : Bool) {n s D : ℕ} {A : Finset ℕ} (G : Greedy true n A)
    (hi : s+D < n) :
    mass s (outside short n s D A) ≤ 1 + weight n A + mass s (residual short n s D A) := by
  classical
  let T := outside short n s D A
  let U := T \ residual short n s D A
  let f := fun p => n-(s+p)
  have up : ∀ p ∈ U, p ≤ D := fun _ h =>
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_sdiff.mp h).1).1).1).2
  have paid : ∀ x ∈ U.image f, Paid 1 n (insert n A) x := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v⟩ := mem_sdiff.mp hp
    exact Classical.byContradiction fun e => v (mem_filter.mpr ⟨u,e⟩)
  have a := charge (by norm_num : (0:ℝ)<1) (n := n) (by
    intro m hm
    rcases mem_insert.mp hm with e | h
    · omega
    · exact (mem_Ico.mp (G.1.1 h)).2.le) paid
  rw [one_mul] at a
  have eq : weight n (U.image f) = mass s U := by
    unfold weight mass
    rw [sum_image]
    · apply sum_congr rfl
      intro p hp
      have := up p hp
      rw [show n-f p = s+p by unfold f; omega]
    · intro p hp q hq e
      have := up p hp
      have := up q hq
      unfold f at e
      omega
  have sub : residual short n s D A ⊆ T := filter_subset _ _
  have t : mass s U + mass s (residual short n s D A) = mass s T := by
    unfold mass
    exact sum_sdiff sub
  rw [eq] at a
  change mass s T ≤ _
  rw [← t]
  exact add_le_add (a.trans (greedy_budget G)) le_rfl

noncomputable abbrev hard := residual false

theorem distant_charge {n s D : ℕ} {A : Finset ℕ} (G : Greedy true n A)
    (hi : s+D < n) :
    mass s (distant n s D A) ≤ 1 + weight n A + mass s (hard n s D A) :=
  residual_charge false G hi

theorem unavoidable_hard (C : ℝ) :
    ∃ a N : ℕ, 0 < a ∧ ∀ n ≥ N, ∀ A, Greedy true n A →
      ∃ s ≤ 1, 2 ∣ n-s ∧
      let D := (Nat.log 2 n)^a
      3 ≤ D ∧ s+D < n ∧
      C < weight n A + mass s (hard n s D A) := by
  obtain ⟨a,N,ha,h⟩ := unavoidable (1+2*C)
  refine ⟨a,N,ha,?_⟩
  intro n hn A G
  obtain ⟨s,hs,ev,lo,hi,t⟩ := h n hn A G
  refine ⟨s,hs,ev,lo,hi,?_⟩
  have z : 0 ≤ mass s (hard n s ((Nat.log 2 n)^a) A) := by unfold mass; positivity
  linarith [distant_charge G hi]

end Erdos460.HeightCharge
#print axioms Erdos460.HeightCharge.height
#print axioms Erdos460.HeightCharge.progression
#print axioms Erdos460.HeightCharge.charge
#print axioms Erdos460.HeightCharge.full_bounds
#print axioms Erdos460.HeightCharge.rough_bounds
#print axioms Erdos460.HeightCharge.full_iff
#print axioms Erdos460.HeightCharge.rough_iff
#print axioms Erdos460.HeightCharge.distant_charge
#print axioms Erdos460.HeightCharge.unavoidable_hard
