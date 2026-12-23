import research.MiddleWindow
open Finset
namespace Erdos460.PowerWindow
open SixReturns HeightCharge

/-- Delete every row with any key owned by a mark touching the forbidden set. -/
def Touch (n s D : ℕ) (A S : Finset ℕ) (p : ℕ) : Prop :=
  ∃ q, Key n s D p q ∧ ∃ m ∈ A, q ∣ m ∧ ∃ x ∈ S, ¬ Nat.Coprime m x

noncomputable def freeRows (n s D Y : ℕ) (A S : Finset ℕ) (B : ℕ) :=
  open Classical in (slow n s D D A B).filter fun p => Y < p ∧ ¬ Touch n s D A S p

private theorem factors {n : ℕ} {S : Finset ℕ} (h : S ⊆ Icc 1 n) :
    (S.biUnion Nat.primeFactors).card ≤ S.card * Nat.log 2 n := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _x ∈ S, Nat.log 2 n := by
      apply sum_le_sum
      intro x hx
      exact height (mem_Icc.mp (h hx)).1 (mem_Icc.mp (h hx)).2
    _ = _ := by simp

private theorem eraseOwners {n s D Y : ℕ} {A S P : Finset ℕ}
    (G : Greedy true n A) (hi : s+D < n) (yp : 0 < Y)
    (hS : S ⊆ Icc 1 n) (small : S.card * Nat.log 2 n * Nat.log 2 n ≤ Y)
    (h : ∀ p ∈ P, Y < p ∧ p ≤ D ∧ Touch n s D A S p) :
    mass s P ≤ 2 := by
  classical
  let M := A.filter fun m => ∃ x ∈ S, ¬ Nat.Coprime m x
  let Q := M.biUnion Nat.primeFactors
  have hit : ∀ m ∈ M, ∃ r ∈ S.biUnion Nat.primeFactors, Nat.Prime r ∧ r ∣ m := by
    intro m hm
    obtain ⟨_,x,hx,bad⟩ := mem_filter.mp hm
    obtain ⟨r,pr,dm,dx⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have := mem_Icc.mp (hS hx)
    exact ⟨r,mem_biUnion.mpr ⟨x,hx,Nat.mem_primeFactors.mpr ⟨pr,dx,by omega⟩⟩,pr,dm⟩
  choose! f hf using hit
  have inj : Set.InjOn f (M : Set ℕ) := by
    intro i hi' j hj e
    by_contra ne
    have d := (hf i hi').2.2
    rw [e] at d
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,(hf j hj).2.1,d,(hf j hj).2.2⟩
      (G.1.2 (mem_filter.mp hi').1 (mem_filter.mp hj).1 ne)
  have cm : M.card ≤ S.card * Nat.log 2 n := by
    rw [← card_image_of_injOn inj]
    exact (card_le_card (image_subset_iff.mpr (fun m hm => (hf m hm).1))).trans (factors hS)
  have cq : Q.card ≤ Y := by
    have sub : M ⊆ Icc 1 n := by
      intro m hm
      have := mem_Ico.mp (G.1.1 (mem_filter.mp hm).1)
      exact mem_Icc.mpr (by omega)
    exact (factors sub).trans ((Nat.mul_le_mul_right _ cm).trans small)
  have keys : ∀ p ∈ P, ∃ q ∈ Q, Key n s D p q := by
    intro p hp
    obtain ⟨q,k,m,hm,d,t⟩ := (h p hp).2.2
    have := mem_Ico.mp (G.1.1 hm)
    exact ⟨q,mem_biUnion.mpr ⟨m,mem_filter.mpr ⟨hm,t⟩,
      Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp k.1).1,d,by omega⟩⟩,k⟩
  apply (family s (R := fun q p => Key n s D p q) keys).trans
  calc
    _ ≤ ∑ _q ∈ Q, (2:ℝ)/Y := by
      apply sum_le_sum
      intro q _
      let U := P.filter fun p => Key n s D p q
      let bit := fun p : ℕ => decide (s+p < q)
      have one : Set.InjOn bit (U : Set ℕ) := by
        intro p hp r hr e
        obtain ⟨a,kp⟩ := mem_filter.mp hp
        obtain ⟨b,kr⟩ := mem_filter.mp hr
        have pd := (h p a).2.1
        have rd := (h r b).2.1
        have heq : s+p < q ↔ s+r < q := by simpa [bit] using e
        by_cases u : s+p < q
        · have v := heq.mp u
          have x := (Nat.mem_primeFactors.mp kp.1).2.1
          have y := (Nat.mem_primeFactors.mp kr.1).2.1
          rcases lt_trichotomy p r with l | l | l
          · have := Nat.le_of_dvd (by omega : 0 < n-(s+p)-(n-(s+r))) (Nat.dvd_sub x y)
            omega
          · exact l
          · have := Nat.le_of_dvd (by omega : 0 < n-(s+r)-(n-(s+p))) (Nat.dvd_sub y x)
            omega
        · exact separated (q := q) hi pd rd (kp.2.resolve_left u) (kr.2.resolve_left (mt heq.mpr u))
      have card : U.card ≤ 2 := by
        simpa [card_image_of_injOn one] using card_le_card (show U.image bit ⊆ (univ : Finset Bool) from subset_univ _)
      calc
        _ ≤ ∑ _p ∈ U, (1:ℝ)/Y := by
          apply sum_le_sum
          intro p hp
          have := (h p (mem_filter.mp hp).1).1
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show Y ≤ s+p by omega))
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
          exact div_le_div_of_nonneg_right (by exact_mod_cast card) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast cq) (by norm_num)

private theorem trim {n s D Y B : ℕ} {A S : Finset ℕ}
    (G : Greedy true n A) (hi : s+D < n) (yp : 0 < Y)
    (hS : S ⊆ Icc 1 n) (small : S.card * Nat.log 2 n * Nat.log 2 n ≤ Y) :
    mass s (slow n s D D A B) ≤ mass s (freeRows n s D Y A S B) + mass 0 (ps Y) + 2 := by
  classical
  let P := slow n s D D A B
  let U := freeRows n s D Y A S B
  let V := P \ U
  let W := V.filter fun p => p ≤ Y
  have src : ∀ p ∈ V, p ∈ sources n s D := by
    intro p hp
    have a := (mem_filter.mp (mem_sdiff.mp hp).1).1
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp a).1).1).1
  have map : W ⊆ ps Y := by
    intro p hp
    obtain ⟨u,v⟩ := mem_filter.mp hp
    have pr := (mem_filter.mp (src p u)).2.1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,v⟩,pr⟩
  have cost : mass s W ≤ mass 0 (ps Y) := by
    apply le_trans (b := mass 0 W)
    · unfold mass
      apply sum_le_sum
      intro p hp
      have pos := (mem_filter.mp (map hp)).2.pos
      rw [zero_add]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_add_left p s)
    · exact sum_le_sum_of_subset_of_nonneg map (by intros; positivity)
  have c : mass s (V \ W) ≤ 2 := by
    apply eraseOwners G hi yp hS small
    intro p hp
    obtain ⟨v,w⟩ := mem_sdiff.mp hp
    have l : Y < p := lt_of_not_ge fun e => w (mem_filter.mpr ⟨v,e⟩)
    obtain ⟨a,b⟩ := mem_sdiff.mp v
    exact ⟨l,(mem_Icc.mp (mem_filter.mp (src p v)).1).2,
      Classical.byContradiction fun t => b (mem_filter.mpr ⟨a,l,t⟩)⟩
  have e : mass s (V \ W) + mass s W = mass s V := by
    unfold mass
    exact sum_sdiff (show W ⊆ V from filter_subset _ _)
  have f : mass s V + mass s U = mass s P := by
    unfold mass
    exact sum_sdiff (show U ⊆ P from filter_subset _ _)
  change mass s P ≤ mass s U + _ + _
  linarith

theorem escape (B : ℕ) (C : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A, Greedy true n A →
      ∃ s ≤ 1, 2 ∣ n-s ∧
      let k := level n
      let D := tower (400*k)
      let Y := tower (k+2)
      ∀ S ⊆ Icc 1 n, S.card ≤ tower k →
        C < weight n A + mass s (freeRows n s D Y A S B) := by
  obtain ⟨N,h⟩ := supply_window (100*((2+2*(B:ℝ))*C+110))
  refine ⟨N,?_⟩
  intro n hn A G
  let s := n%2
  let k := level n
  let D := tower (400*k)
  let Y := tower (k+2)
  have hs : s ≤ 1 := by unfold s; omega
  have ev : 2 ∣ n-s := by unfold s; omega
  refine ⟨s,hs,ev,?_⟩
  intro _ _ _ S sub size
  obtain ⟨hk,t⟩ := h n hn s hs
  obtain ⟨ly,_,lo,np,big⟩ := window (n := n) (k := k) rfl hk hs
  have hi : s+D < n := by change 1 < n-(s+D) at np; omega
  have small : S.card * Nat.log 2 n * Nat.log 2 n ≤ Y := by
    have eq : Y = (tower k)^4 := by
      unfold Y tower
      rw [pow_add,← pow_mul]
      rfl
    rw [eq]
    calc
      _ ≤ tower k * tower k * tower k := Nat.mul_le_mul (Nat.mul_le_mul size ly) ly
      _ ≤ (tower k)^4 := by
        rw [show tower k*tower k*tower k = (tower k)^3 by ring]
        exact Nat.pow_le_pow_right (by unfold tower; positivity) (by decide)
  have a := account true G hs lo hi
  have b := residual_charge true G hi
  have c := missing (short := true) G hs ev lo (le_refl D) np big
  have d := delay_charge G hi (le_refl D) B
  have e := trim (B := B) G hi (by unfold Y tower; positivity : 0 < Y) sub small
  have z : 0 ≤ mass 0 (ps Y) := by unfold mass; positivity
  have w : 0 ≤ weight n A := ProblemSpec.weight_nonneg n A
  have u : 0 ≤ mass s (freeRows n s D Y A S B) := by unfold mass; positivity
  have v : 0 ≤ mass 0 (sources n s D) := by unfold mass; positivity
  change C < weight n A + mass s (freeRows n s D Y A S B)
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2+2*B)
  change 100*((2+2*(B:ℝ))*C+110) + 100*mass 0 (ps Y) < mass 0 (sources n s D) at t
  change 3 ≤ D at lo
  norm_num [rate,costDiv] at a c
  have mul := mul_nonneg (Nat.cast_nonneg (α := ℝ) B) u
  unfold D Y k at *
  linarith only [a,b,c,d,e,t,z,w,u,v,mul]

theorem fresh_owner {n s D Y B p : ℕ} {A S : Finset ℕ}
    (h : p ∈ freeRows n s D Y A S B) :
    Y < p ∧ p ≤ D ∧ ∃ q m, Key n s D p q ∧ m ∈ A \ roughSet n ∧
      m < n-(s+p) ∧ q ∣ m ∧ (∀ x ∈ S, Nat.Coprime m x) ∧
      B*(s+p) < m.primeFactors.card*(n-m) := by
  classical
  obtain ⟨r,l,t⟩ := mem_filter.mp h
  obtain ⟨v,no⟩ := mem_filter.mp r
  have src := (mem_filter.mp (mem_filter.mp (mem_filter.mp v).1).1).1
  obtain ⟨q,k,m,u,a,d⟩ := later_of_live v
  have z := (mem_sdiff.mp u).1
  exact ⟨l,(mem_Icc.mp (mem_filter.mp src).1).2,q,m,k,u,a,d,
    fun x hx => Classical.byContradiction fun bad => t ⟨q,k,m,z,d,x,hx,bad⟩,
    lt_of_not_ge fun e => no m z q ⟨k,a,d,e⟩⟩

theorem rough_escape (B : ℕ) (R C : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ProblemSpec.forcedWeight n ≤ R →
      ∀ A, Greedy true n A → ∃ s ≤ 1, 2 ∣ n-s ∧
      ∀ S ⊆ Icc 1 n, S.card ≤ tower (level n) →
        C < properWeight n A + mass s (freeRows n s (tower (400*level n))
          (tower (level n+2)) A S B) := by
  obtain ⟨N,h⟩ := escape B (R+C)
  refine ⟨N,?_⟩
  intro n hn r A G
  obtain ⟨s,hs,e,v⟩ := h n hn A G
  refine ⟨s,hs,e,?_⟩
  intro S sub c
  have t := v S sub c
  rw [ProblemSpec.full_split G] at t
  linarith

/-- It suffices to bound the remaining probe mass after one adaptive deletion. -/
theorem full_of_cover (B : ℕ)
    (cover : ∀ R : ℝ, ∃ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ A, Greedy true n A →
      weight n A ≤ R → ∀ s ≤ 1, 2 ∣ n-s →
      ∃ S ⊆ Icc 1 n, S.card ≤ tower (level n) ∧
        mass s (freeRows n s (tower (400*level n)) (tower (level n+2)) A S B) ≤ M) :
    ProblemSpec.FullDiverges true := by
  intro R
  obtain ⟨M,N,h⟩ := cover R
  obtain ⟨K,g⟩ := escape B (R+M)
  refine ⟨max N K,?_⟩
  intro n hn A G
  by_contra! low
  obtain ⟨s,hs,e,u⟩ := g n (le_max_right _ _ |>.trans hn) A G
  obtain ⟨S,a,b,c⟩ := h n (le_max_left _ _ |>.trans hn) A G low s hs e
  exact (not_lt_of_ge (add_le_add low c)) (u S a b)

end Erdos460.PowerWindow
#print axioms Erdos460.PowerWindow.escape
#print axioms Erdos460.PowerWindow.fresh_owner
#print axioms Erdos460.PowerWindow.rough_escape
#print axioms Erdos460.PowerWindow.full_of_cover
