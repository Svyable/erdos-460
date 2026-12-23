import research.PrefixNeighbors
import Oscillation

open Finset
namespace Erdos460.ExpiryWindow
open ProblemSpec PrefixNeighbors

/-- Admit any mark that is rough now or was rough at age at least H
at some endpoint in the preceding H steps. Count each mark once. -/
noncomputable def pool (n H : ℕ) : Finset ℕ :=
  open Classical in (Ico 1 n).filter fun m =>
    Rough m (n-m) ∨ ∃ t ≤ n, n-t ≤ H ∧ m+H ≤ t ∧ Rough m (t-m)

private theorem small {H : ℕ} (h : 0 < H) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ H < p ∧ p ≤ H^2) :
    (∑ p ∈ P, (1:ℝ)/p) ≤ 2 := by
  have c : (∑ p ∈ P, H^2 / p) ≤ H^2 := by
    let I := Ioc 0 (H^2)
    calc
      _ = ∑ p ∈ P, ∑ x ∈ I, if p ∣ x then 1 else 0 := by
        apply sum_congr rfl
        intro p _
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
        exact (Nat.Ioc_filter_dvd_card_eq_div _ _).symm
      _ ≤ ∑ _x ∈ I, 1 := by
        rw [sum_comm]
        apply sum_le_sum
        intro x hx
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
        apply card_le_one.mpr
        intro p h₁ q h₂
        obtain ⟨a,b⟩ := mem_filter.mp h₁
        obtain ⟨u,v⟩ := mem_filter.mp h₂
        by_contra ne
        have cop := (Nat.coprime_primes (hp p a).1 (hp q u).1).mpr ne
        have z := Nat.le_of_dvd (mem_Ioc.mp hx).1 (cop.mul_dvd_of_dvd_of_dvd b v)
        have big := Nat.mul_lt_mul_of_lt_of_lt (hp p a).2.1 (hp q u).2.1
        rw [← sq] at big
        exact (not_lt_of_ge (z.trans (mem_Ioc.mp hx).2)) big
      _ = _ := by simp [I]
  have pos : 0 < (H:ℝ)^2 := by positivity
  apply le_of_mul_le_mul_left _ pos
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, 2 * ((H^2 / p : ℕ):ℝ) := by
      apply sum_le_sum
      intro p a
      obtain ⟨pr,_,le⟩ := hp p a
      have pp := pr.pos
      have e := Nat.div_add_mod (H^2) p
      have u := Nat.mod_lt (H^2) pp
      have v := Nat.mul_le_mul_left p (Nat.div_pos le pp)
      rw [mul_one_div,div_le_iff₀ (by exact_mod_cast pp : (0:ℝ) < p)]
      exact_mod_cast (show H^2 ≤ 2*(H^2/p)*p by nlinarith)
    _ ≤ _ := by
      rw [← mul_sum,mul_comm ((H:ℝ)^2)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast c) (by norm_num)

private theorem large {H n : ℕ} (h : 0 < H) (hn : H ≤ n) (height : n ≤ 2^H)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ H^2 < p ∧
      ∃ r < H, p ∣ n-r) :
    (∑ p ∈ P, (1:ℝ)/p) ≤ 1 := by
  have dvd : (∏ p ∈ P, p) ∣ ∏ r ∈ range H, (n-r) := by
    apply prod_primes_dvd _ (fun p a => (hp p a).1.prime)
    intro p a
    obtain ⟨r,l,d⟩ := (hp p a).2.2
    exact dvd_trans d (dvd_prod_of_mem (fun i => n-i) (mem_range.mpr l))
  have pos : 0 < ∏ r ∈ range H, (n-r) := by
    apply prod_pos
    intro r a
    have := mem_range.mp a
    omega
  have c : P.card ≤ H^2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ = ∏ _p ∈ P, (2:ℕ) := by simp
      _ ≤ ∏ p ∈ P, p := prod_le_prod (fun p a => (hp p a).1.two_le)
      _ ≤ ∏ r ∈ range H, (n-r) := Nat.le_of_dvd pos dvd
      _ ≤ ∏ _r ∈ range H, 2^H := prod_le_prod (fun r _ => (Nat.sub_le n r).trans height)
      _ = _ := by rw [prod_const,card_range,← pow_mul,← sq]
  calc
    _ ≤ ∑ _p ∈ P, 1 / ((H:ℝ)^2) := by
      apply sum_le_sum
      intro p a
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hp p a).2.1.le)
    _ ≤ 1 := by
      rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast c

private theorem cost {H n : ℕ} (h : 0 < H) (hn : H ≤ n) (height : n ≤ 2^H)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ H < p ∧
      ∃ r < H, p ∣ n-r) :
    (∑ p ∈ P, (1:ℝ)/p) ≤ 3 := by
  have a := small h (P.filter fun p => p ≤ H^2) (by
    intro p e
    obtain ⟨u,v⟩ := mem_filter.mp e
    exact ⟨(hp p u).1,(hp p u).2.1,v⟩)
  have b := large h hn height (P.filter fun p => ¬ p ≤ H^2) (by
    intro p e
    obtain ⟨u,v⟩ := mem_filter.mp e
    exact ⟨(hp p u).1,lt_of_not_ge v,(hp p u).2.2⟩)
  rw [← sum_filter_add_sum_filter_not P (fun p => p ≤ H^2)]
  linarith

/-- The entire union, even with the time chosen separately for each mark. -/
theorem expired_le_three {n H : ℕ} (h : 0 < H) (hn : H ≤ n) (height : n ≤ 2^H) :
    weight n (pool n H \ roughSet n) ≤ 3 := by
  classical
  let S := pool n H \ roughSet n
  have ex : ∀ m ∈ S, ∃ p : ℕ, p.Prime ∧ H < p ∧ p ∣ m ∧ p ≤ n-m ∧ n-m < p+H := by
    intro m a
    obtain ⟨u,v⟩ := mem_sdiff.mp a
    obtain ⟨b,r⟩ := mem_filter.mp u
    have bad : ¬ Rough m (n-m) := fun z => v (mem_filter.mpr ⟨b,z⟩)
    obtain ⟨t,tn,g,mt,w⟩ := r.resolve_left bad
    have ne : m ≠ 1 := fun e => bad (Or.inl e)
    have no : ¬ ∀ p : ℕ, p.Prime → p ∣ m → n-m < p := fun z => bad (Or.inr z)
    push Not at no
    obtain ⟨p,pr,d,l⟩ := no
    have := w.resolve_left ne p pr d
    exact ⟨p,pr,by omega,d,l,by omega⟩
  choose! f hf using ex
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb eq
    have u := hf a ha
    have v := hf b hb
    rw [eq] at u
    obtain ⟨_,la,da,ea,ga⟩ := u
    obtain ⟨_,lb,db,eb,gb⟩ := v
    rcases lt_trichotomy a b with l|l|l
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub db da)
      omega
    · exact l
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub da db)
      omega
  have pay : (∑ p ∈ S.image f, (1:ℝ)/p) ≤ 3 := by
    apply cost h hn height
    intro p a
    obtain ⟨m,u,rfl⟩ := mem_image.mp a
    obtain ⟨pr,l,d,e,g⟩ := hf m u
    refine ⟨pr,l,n-m-f m,by omega,?_⟩
    rw [show n-(n-m-f m) = m+f m by omega]
    exact dvd_add d (dvd_refl _)
  rw [sum_image inj] at pay
  apply le_trans _ pay
  apply sum_le_sum
  intro m u
  have pos := (hf m u).1.pos
  exact one_div_le_one_div_of_le (by exact_mod_cast pos)
    (by exact_mod_cast (hf m u).2.2.2.1)

theorem pool_le {n H : ℕ} (h : 0 < H) (hn : H ≤ n) (height : n ≤ 2^H) :
    weight n (pool n H) ≤ forcedWeight n + 3 := by
  classical
  have sub : roughSet n ⊆ pool n H := by
    intro m a
    obtain ⟨u,v⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨u,Or.inl v⟩
  have e : weight n (pool n H \ roughSet n) + forcedWeight n = weight n (pool n H) :=
    sum_sdiff sub
  linarith only [e,expired_le_three h hn height]

/-- Every genuinely rough mark survives the earlier-collision filter. -/
theorem rough_kept {b : Bool} {n : ℕ} {A : Finset ℕ} (G : Greedy b n A) :
    roughSet n ⊆ keep n A := by
  classical
  intro m a
  obtain ⟨u,v⟩ := mem_filter.mp a
  have mn := (mem_Ico.mp u).2
  have zero : load n m = 0 := by
    apply sum_eq_zero
    intro x hx
    apply ite_eq_right
    rintro ⟨l,d⟩
    obtain ⟨p,pr,pm,px⟩ := Nat.Prime.not_coprime_iff_dvd.mp d
    have small := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub px pm)
    have := (mem_Ico.mp hx).2
    rcases v with e|r
    · exact pr.not_dvd_one (e ▸ pm)
    · have := r p pr pm
      omega
  have pos : 0 < total n := by
    unfold total weight
    apply sum_pos
    · intro x hx
      have := Nat.sub_pos_of_lt (mem_Ico.mp hx).2
      positivity
    · exact ⟨m,u⟩
  refine mem_filter.mpr ⟨rough_forced G a,?_⟩
  rw [zero]
  have := Nat.sub_pos_of_lt mn
  positivity

theorem transfer {n H : ℕ} (h : 0 < H) (hn : H ≤ n) (height : n ≤ 2^H)
    {b : Bool} {A : Finset ℕ} (G : Greedy b n A) :
    weight n (pool n H) ≤ weight n (keep n A) + 3 := by
  apply (pool_le h hn height).trans
  apply add_le_add_left
  apply sum_le_sum_of_subset_of_nonneg (rough_kept G)
  intros; positivity

/-- Even the most favorable admissible window has exactly the pointwise
divergence criterion of the forced sum. -/
theorem rough_iff (b : Bool) :
    RoughDiverges b ↔ ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, ∀ A, Greedy b n A →
      ∃ H : ℕ, 0 < H ∧ H ≤ n ∧ n ≤ 2^H ∧ C < weight n (pool n H) := by
  classical
  constructor
  · intro yes C
    obtain ⟨K,k⟩ := yes C
    refine ⟨K+1,fun n hn A G => ⟨n,by omega,le_rfl,Nat.lt_two_pow_self.le,?_⟩⟩
    apply lt_of_lt_of_le (k n (by omega) A G)
    have sub : roughSet n ⊆ pool n n := by
      intro m a
      obtain ⟨u,v⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨u,Or.inl v⟩
    apply sum_le_sum_of_subset_of_nonneg sub
    intros; positivity
  · intro yes C
    obtain ⟨K,k⟩ := yes (C+3)
    refine ⟨K,fun n hn A G => ?_⟩
    obtain ⟨H,h,l,e,g⟩ := k n hn A G
    linarith only [g,pool_le h l e]

/-- Without a height restriction, even one step loses arbitrarily much
mass from marks older than any prescribed window. -/
theorem unbounded_loss (H K : ℕ) (h : 0 < H) (C : ℝ) :
    ∃ n ≥ K, H ≤ n ∧ C < weight n (pool n H \ roughSet n) := by
  classical
  obtain ⟨y,hy⟩ := oddPrimeSum_unbounded (C + ∑ p ∈ range (H+1), 1/(p:ℝ))
  let P := (Icc 3 y).filter Nat.Prime
  let S := P \ (P ∩ range (H+1))
  have big : C < ∑ p ∈ S, 1/(p:ℝ) := by
    have u := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ))
      (show P ∩ range (H+1) ⊆ range (H+1) from inter_subset_right) (by intros; positivity)
    have e := sum_sdiff (f := fun p : ℕ => 1/(p:ℝ))
      (show P ∩ range (H+1) ⊆ P from inter_subset_left)
    change _ < ∑ p ∈ P, 1/(p:ℝ) at hy
    unfold S
    linarith
  let n := (y+K+H+3).factorial
  have tall : y+K+H+3 ≤ n := Nat.self_le_factorial _
  have div : ∀ q : ℕ, 0 < q → q ≤ y → q ∣ n :=
    fun _ pos le => Nat.dvd_factorial pos (by omega)
  have spec : ∀ p ∈ S, p.Prime ∧ H < p ∧ p ≤ y := by
    intro p a
    obtain ⟨u,v⟩ := mem_sdiff.mp a
    obtain ⟨b,c⟩ := mem_filter.mp u
    exact ⟨c,lt_of_not_ge fun l => v (mem_inter.mpr ⟨u,mem_range.mpr (by omega)⟩),
      (mem_Icc.mp b).2⟩
  let f := fun p => n-p
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro p a q b e
    have := (spec p a).2.2
    have := (spec q b).2.2
    unfold f at e
    omega
  refine ⟨n,by omega,by omega,lt_of_lt_of_le big ?_⟩
  unfold weight
  apply sum_le_sum_of_injOn f inj
  · apply image_subset_iff.mpr
    intro p a
    obtain ⟨pr,l,u⟩ := spec p a
    have pm := Nat.dvd_sub (div p pr.pos u) (dvd_refl p)
    unfold f
    apply mem_sdiff.mpr
    constructor
    · refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),Or.inr
        ⟨n-1,by omega,by omega,by omega,Or.inr ?_⟩⟩
      intro q pq qm
      by_contra z
      have d := Nat.dvd_sub (div q pq.pos (by omega)) qm
      rw [show n-(n-p)=p by omega] at d
      have := (pr.dvd_iff_eq pq.ne_one).mp d
      omega
    · intro b
      rcases (mem_filter.mp b).2 with e|w
      · exact pr.not_dvd_one (e ▸ pm)
      · have := w p pr pm
        omega
  · intro p a
    have := (spec p a).2.2
    rw [show n-f p = p by unfold f; omega]
  · intros; positivity

/-- The witnesses can use their original denominators, even when their
endpoints differ. A mark must only be counted once. -/
theorem adaptive {n H : ℕ} (h : 0 < H) (hn : H ≤ n) (height : n ≤ 2^H)
    (S : Finset ℕ) (t : ℕ → ℕ)
    (old : ∀ m ∈ S, 0 < m ∧ t m ≤ n ∧ n-t m ≤ H ∧ m+H ≤ t m ∧ Rough m (t m-m)) :
    (∑ m ∈ S, 1 / ((t m-m:ℕ):ℝ)) ≤ forcedWeight n + 4 := by
  classical
  let f := fun i : ℕ => 1 / ((H+i:ℕ):ℝ)
  have mono : ∀ i j, i ≤ j → f j ≤ f i := by
    intro i j le
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_left le H)
  have diff : (∑ i ∈ range n, (f (i-H) - f i)) ≤ 1 := by
    rw [sum_sub_distrib,sub_le_iff_le_add]
    have b : (∑ i ∈ range H, f (i-H)) = 1 := by
      rw [sum_congr rfl (g := fun _ => f 0) (by
        intro i hi
        rw [Nat.sub_eq_zero_of_le (mem_range.mp hi).le])]
      simp [f,ne_of_gt h]
    have e : (∑ i ∈ range (H+n), f (i-H)) = 1 + ∑ i ∈ range n, f i := by
      rw [sum_range_add,b]
      simp
    rw [← e]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; unfold f; positivity)
  have sub : S ⊆ pool n H := by
    intro m a
    obtain ⟨p,u,v,w,z⟩ := old m a
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),Or.inr ⟨t m,u,v,w,z⟩⟩
  have bill : weight n S ≤ forcedWeight n + 3 := by
    apply le_trans _ (pool_le h hn height)
    apply sum_le_sum_of_subset_of_nonneg sub
    intros; positivity
  have gap : (∑ m ∈ S, 1 / ((t m-m:ℕ):ℝ)) - weight n S ≤ 1 := by
    unfold weight
    rw [← sum_sub_distrib]
    apply le_trans _ diff
    let g := fun m => n-m-H
    have inj : Set.InjOn g (S : Set ℕ) := by
      intro i a j b e
      obtain ⟨_,u,_,v,_⟩ := old i a
      obtain ⟨_,w,_,z,_⟩ := old j b
      unfold g at e
      omega
    apply sum_le_sum_of_injOn g inj
    · apply image_subset_iff.mpr
      intro m a
      obtain ⟨p,u,v,w,_⟩ := old m a
      exact mem_range.mpr (by unfold g; omega)
    · intro m a
      obtain ⟨p,u,v,w,_⟩ := old m a
      unfold f g
      rw [show H+(n-m-H)=n-m by omega]
      apply sub_le_sub _ le_rfl
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < H+(n-m-H-H) by omega))
        (by exact_mod_cast (show H+(n-m-H-H) ≤ t m-m by omega))
    · intro i _ _
      exact sub_nonneg.mpr (mono _ _ (Nat.sub_le _ _))
  linarith only [gap,bill]

end Erdos460.ExpiryWindow
#print axioms Erdos460.ExpiryWindow.expired_le_three
#print axioms Erdos460.ExpiryWindow.pool_le
#print axioms Erdos460.ExpiryWindow.rough_kept
#print axioms Erdos460.ExpiryWindow.transfer
#print axioms Erdos460.ExpiryWindow.rough_iff
#print axioms Erdos460.ExpiryWindow.unbounded_loss
#print axioms Erdos460.ExpiryWindow.adaptive
