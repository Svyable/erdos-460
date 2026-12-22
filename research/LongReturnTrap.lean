import research.CumulativeEscape
open Finset
namespace Erdos460.LongReturnTrap
open CumulativeEscape

/-- In a sufficiently rich residue class, choose the small centre b and
freeze the residue of all probes at every prime up to L. -/
theorem rich {L : ℕ} (h : 2 ≤ L) (even : 2 ∣ L) (C : ℝ) :
    ∃ (P : Finset ℕ) (t b : ℕ), 0 < b ∧ b < L ∧ ¬ 2 ∣ b ∧
      (∀ p ∈ P, Nat.Prime p ∧ L < p ∧ L ∣ p-b ∧
        ∀ q, Nat.Prime q → q ≤ L → p ≡ t [MOD q]) ∧
      C < ∑ p ∈ P, 1 / (p:ℝ) := by
  classical
  let M := L.factorial
  obtain ⟨y,hy⟩ := oddPrimeSum_unbounded
    ((M:ℝ)*C + ∑ p ∈ range (L+1), 1/(p:ℝ))
  let U := (Icc 3 y).filter Nat.Prime
  let S := U \ (U ∩ range (L+1))
  have big : (M:ℝ)*C < ∑ p ∈ S, 1/(p:ℝ) := by
    have u := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ))
      (show U ∩ range (L+1) ⊆ range (L+1) from inter_subset_right) (by intros; positivity)
    have e := sum_sdiff (f := fun p : ℕ => 1/(p:ℝ))
      (show U ∩ range (L+1) ⊆ U from inter_subset_left)
    change _ < ∑ p ∈ U, 1/(p:ℝ) at hy
    unfold S
    linarith
  have mp : 0 < M := Nat.factorial_pos _
  have map : ∀ p ∈ S, p%M ∈ range M := fun _ _ => mem_range.mpr (Nat.mod_lt _ mp)
  have ex : ∃ t ∈ range M, C < ∑ p ∈ S.filter (fun p => p%M=t), 1/(p:ℝ) := by
    by_contra! no
    rw [← sum_fiberwise_of_maps_to map (fun p => 1/(p:ℝ))] at big
    have u := sum_le_sum no
    rw [sum_const,card_range,nsmul_eq_mul] at u
    exact (not_lt_of_ge u) big
  obtain ⟨t,ht,htC⟩ := ex
  let P := S.filter fun p => p%M = t
  have data : ∀ p ∈ P, Nat.Prime p ∧ L < p ∧ p ≡ t [MOD M] := by
    intro p hp
    obtain ⟨sp,e⟩ := mem_filter.mp hp
    obtain ⟨u,x⟩ := mem_sdiff.mp sp
    refine ⟨(mem_filter.mp u).2,?_,?_⟩
    · by_contra l
      exact x (mem_inter.mpr ⟨u,mem_range.mpr (by omega)⟩)
    · exact e.trans (Nat.mod_eq_of_lt (mem_range.mp ht)).symm
  have dl : L ∣ M := Nat.dvd_factorial (by omega) le_rfl
  let b := t%L
  by_cases ne : P.Nonempty
  · obtain ⟨p,hp⟩ := ne
    obtain ⟨pr,lp,c⟩ := data p hp
    have odd : ¬ 2 ∣ b := by
      intro d
      have f : p%L = b := c.of_dvd dl
      have z : 2 ∣ p := (Nat.mod_modEq p L).dvd_iff even |>.mp (f.symm ▸ d)
      have := (pr.dvd_iff_eq (by decide : 2 ≠ 1)).mp z
      omega
    refine ⟨P,t,b,by omega,Nat.mod_lt _ (by omega),odd,?_,htC⟩
    intro r hr
    obtain ⟨pr',lr,c'⟩ := data r hr
    have f : r%L = b := c'.of_dvd dl
    refine ⟨pr',lr,?_,fun q hq l => c'.of_dvd (Nat.dvd_factorial hq.pos l)⟩
    rw [← f]
    exact (Nat.mod_modEq r L).dvd'
  · refine ⟨P,t,1,by decide,by omega,by decide,?_,htC⟩
    exact fun p hp => False.elim (ne ⟨p,hp⟩)

theorem liftExtra {L D b t : ℕ} (lb : b < L) (_odd : ¬ 2 ∣ b)
    (le : L ≤ D) (hL : 2 ≤ L) (K Y : ℕ) (kd : D ≤ Y) (ky : Y ≤ K) (f : ℕ → ℕ) :
    ∃ n, K < n ∧ n < K + 2*4^Y ∧ D < n ∧ 2 ∣ n ∧
      (∀ q : ℕ, q.Prime → q ≤ L → ¬ q ∣ n-b ∧ ¬ n ≡ t [MOD q] ∨ q = 2) ∧
      (∀ q : ℕ, q.Prime → L < q → q ≤ D → q ∣ n-b) ∧
      ∀ q : ℕ, q.Prime → D < q → q ≤ Y → n ≡ f q [MOD q] := by
  classical
  let a := fun q : ℕ => if D < q then f q else if L < q then b else if q = 2 then 0 else
    if b+1 ≡ t [MOD q] then b+2 else b+1
  let P := (Icc 2 Y).filter Nat.Prime
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset a id P
    (fun _ hp => (mem_filter.mp hp).2.ne_zero)
    (fun _ hp _ hq e => (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr e)
  let M := primorial Y
  let n := x%M + M*(K/M+1)
  have mp : 0 < M := primorial_pos Y
  have r : x%M < M := Nat.mod_lt _ mp
  have krem : K%M < M := Nat.mod_lt _ mp
  have e := Nat.mod_add_div K M
  have c : M ≤ 4^Y := primorial_le_four_pow Y
  have big : K < n ∧ n < K+2*4^Y := by
    unfold n
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hit : ∀ q : ℕ, q.Prime → q ≤ Y → n ≡ a q [MOD q] := by
    intro q hq h
    have t' : x ≡ a q [MOD q] := hx q (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,h⟩,hq⟩)
    have d : q ∣ M := hq.dvd_primorial_iff.mpr h
    have u : x%M ≡ a q [MOD q] := ((Nat.mod_modEq x M).of_dvd d).trans t'
    have v := dvd_mul_of_dvd_left d (K/M+1)
    simpa [n] using u.add v.modEq_zero_nat
  refine ⟨n,big.1,big.2,by omega,?_,?_,?_,?_⟩
  · apply Nat.modEq_zero_iff_dvd.mp
    simpa [a,not_lt_of_ge hL,not_lt_of_ge (hL.trans le)] using
      hit 2 Nat.prime_two (by omega)
  · intro q hq lo
    by_cases e : q = 2
    · exact Or.inr e
    have l := hq.two_le
    have c := hit q hq (by omega)
    simp only [a,ite_eq_right (not_lt_of_ge (lo.trans le)),ite_eq_right (not_lt_of_ge lo),ite_eq_right e] at c
    have no : ¬ b+1 ≡ b+2 [MOD q] := by
      intro r
      have d := r.dvd'
      rw [show b+2-(b+1) = 1 by omega] at d
      exact hq.not_dvd_one d
    left
    constructor
    · intro qd
      have eq := (Nat.modEq_iff_dvd' (by omega : b ≤ n)).mpr qd
      split at c
      · have d := (eq.trans c).dvd'
        rw [show b+2-b=2 by omega] at d
        have := Nat.le_of_dvd (by decide : 0 < 2) d
        omega
      · have d := (eq.trans c).dvd'
        rw [show b+1-b=1 by omega] at d
        exact hq.not_dvd_one d
    · intro nt
      split at c
      · rename_i u
        exact no ((u.trans nt.symm).trans c)
      · rename_i u
        exact u (c.symm.trans nt)
  · intro q hq lo hi
    have z := hit q hq (hi.trans kd)
    simp only [a,ite_eq_right (not_lt_of_ge hi),ite_eq_left lo] at z
    exact z.symm.dvd'

  · intro q hq lo hi
    simpa only [a,ite_eq_left lo] using hit q hq hi

private theorem lift {L D b t : ℕ} (lb : b < L) (_odd : ¬ 2 ∣ b)
    (le : L ≤ D) (hL : 2 ≤ L) (K : ℕ) (kd : D ≤ K) :
    ∃ n, K < n ∧ n < K + 2*4^D ∧ D < n ∧ 2 ∣ n ∧
      (∀ q : ℕ, q.Prime → q ≤ L → ¬ q ∣ n-b ∧ ¬ n ≡ t [MOD q] ∨ q = 2) ∧
      ∀ q : ℕ, q.Prime → L < q → q ≤ D → q ∣ n-b := by
  obtain ⟨n,u,v,w,e,a,c,_⟩ := liftExtra (t := t) lb _odd le hL K D le_rfl kd id
  exact ⟨n,u,v,w,e,a,c⟩

theorem selected_cap {n b D : ℕ} {A : Finset ℕ} (G : Greedy true n A)
    (hb : n-b ∈ A) :
    weight n (A.filter fun m => b < n-m ∧ n-m ≤ D) ≤ 2 ^ (holes n b D).card := by
  classical
  let T := A.filter fun m => b < n-m ∧ n-m ≤ D
  have into : ∀ m ∈ T, n-m-b ∈ supported (holes n b D) D := by
    intro m hm
    obtain ⟨r,lo,hi⟩ := mem_filter.mp hm
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr (by omega),?_⟩
    intro p hp d
    have l := Nat.le_of_dvd (show 0 < n-m-b by omega) d
    refine mem_holes.mpr ⟨hp,by omega,?_⟩
    intro ps
    have pm := Nat.dvd_sub ps d
    rw [show n-b-(n-m-b) = m by omega] at pm
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,pm,ps⟩ (G.1.2 r hb (by omega))
  have inj : Set.InjOn (fun m : ℕ => n-m-b) (T : Set ℕ) := by
    intro i hi j hj e
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    change n-i-b = n-j-b at e
    omega
  apply le_trans _ (smooth_bill (holes n b D) D (fun _ h => (mem_holes.mp h).1))
  unfold weight
  apply sum_le_sum_of_injOn _ inj (image_subset_iff.mpr into)
  · intro i hi
    have h := (mem_filter.mp hi).2.1
    exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < n-i-b by omega))
      (by exact_mod_cast Nat.sub_le (n-i) b)
  · intros; positivity

/-- Arbitrarily much prime-probe mass can be pushed beyond any fixed
return count, with a bounded selected tail through the very same cutoff.
No assertion about offsets after D. -/
theorem trap_intervals (J : ℕ) (C : ℝ) (K : ℕ) :
    ∃ D ≥ K, ∃ b : ℕ, ∃ P : Finset ℕ, ∀ X ≥ D,
    ∃ n, X < n ∧ n < X + 2*4^D ∧ (∀ p ∈ P, 2*(J+1) < p) ∧ D < n ∧ 2 ∣ n ∧
      0 < b ∧ b < 2*(J+1) ∧
      C < (∑ p ∈ P, 1/(p:ℝ)) ∧
      (∀ p ∈ P, Nat.Prime p ∧ b < p ∧ p ≤ D ∧ ¬ p ∣ n) ∧
      ∀ A, Greedy true n A → n-b ∈ A ∧
        weight n (A.filter fun m => b < n-m ∧ n-m ≤ D) ≤ (2:ℝ)^(2*(J+1)) ∧
        ∀ p ∈ P, ∀ m ∈ insert n A, n-p < m → ∀ q : ℕ, q.Prime → q ∣ m →
          q ∣ n-p → m = n-b ∧ J*q < m-(n-p) := by
  classical
  let L := 2*(J+1)
  have hL : 2 ≤ L := by unfold L; omega
  obtain ⟨P,t,b,pos,lb,odd,data,big⟩ := rich hL (dvd_mul_right 2 (J+1)) C
  let D := K+L+P.sup id
  have ld : L ≤ D := by unfold D; omega
  have pd : ∀ p ∈ P, p ≤ D := by
    intro p hp
    have u : p ≤ P.sup id := Finset.le_sup (f := id) hp
    unfold D; omega
  refine ⟨D,by unfold D; omega,b,P,?_⟩
  intro X hX
  obtain ⟨n,kn,bound,dn,ev,small,high⟩ := lift (t := t) lb odd ld hL X hX
  have rough : n-b ∈ roughSet n := by
    refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),Or.inr ?_⟩
    intro q hq d
    by_contra lo
    rcases small q hq (by omega) with f | e
    · exact f.1 d
    · subst q; omega
  refine ⟨n,kn,bound,fun p hp => (data p hp).2.1,dn,ev,pos,lb,big,?_,?_⟩
  · intro p hp
    obtain ⟨pr,l,_,_⟩ := data p hp
    have d := high p pr l (pd p hp)
    refine ⟨pr,by omega,pd p hp,?_⟩
    intro a
    have t' := Nat.dvd_sub a d
    rw [show n-(n-b) = b by omega] at t'
    have := Nat.le_of_dvd pos t'
    omega
  intro A G
  have hb := rough_forced G rough
  refine ⟨hb,?_,?_⟩
  · have sub : holes n b D ⊆ Icc 1 L := by
      intro q hq
      obtain ⟨pr,l,m⟩ := mem_holes.mp hq
      exact mem_Icc.mpr ⟨pr.one_le,le_of_not_gt fun u => m (high q pr u l)⟩
    have c : (holes n b D).card ≤ L := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card sub
    exact (selected_cap G hb).trans (pow_le_pow_right₀ (by norm_num) c)
  intro p hp m hm lt q hq qm qx
  obtain ⟨pr,l,d,pt⟩ := data p hp
  have dp := pd p hp
  have mn : m ≤ n := by
    rcases mem_insert.mp hm with e | h
    · omega
    · exact (mem_Ico.mp (G.1.1 h)).2.le
  have u := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub qm qx)
  have ql : L < q := by
    by_contra lo
    have c := (Nat.modEq_iff_dvd' (by omega : p ≤ n)).mpr qx
    rcases small q hq (by omega) with h | e
    · exact h.2 (c.symm.trans (pt q hq (by omega)))
    · subst q
      have z : 2 ∣ p := by omega
      have := (pr.dvd_iff_eq (by decide : 2 ≠ 1)).mp z
      omega
  have qb := high q hq ql (by omega)
  have eq : m = n-b := by
    rcases mem_insert.mp hm with e | h
    · subst m
      exact False.elim (selected_avoids_prime_of_dvd_n G hb hq qm qb)
    · by_contra ne
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,qm,qb⟩ (G.1.2 h hb ne)
  have cop : Nat.Coprime L q := by
    apply Nat.Coprime.symm
    exact hq.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by omega : 0 < L) h; omega
  have g : m-(n-p) = p-b := by omega
  have dl : L ∣ m-(n-p) := by rw [g]; exact d
  have v := Nat.le_of_dvd (Nat.sub_pos_of_lt lt)
    (cop.mul_dvd_of_dvd_of_dvd dl (Nat.dvd_sub qm qx))
  exact ⟨eq,lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by unfold L; omega : J < L) hq.pos) v⟩

theorem trap (J : ℕ) (C : ℝ) (K : ℕ) :
    ∃ n D b : ℕ, ∃ P : Finset ℕ, K < n ∧ K ≤ D ∧ D < n ∧ 2 ∣ n ∧
      0 < b ∧ b < 2*(J+1) ∧
      C < (∑ p ∈ P, 1/(p:ℝ)) ∧
      (∀ p ∈ P, Nat.Prime p ∧ b < p ∧ p ≤ D ∧ ¬ p ∣ n) ∧
      ∀ A, Greedy true n A → n-b ∈ A ∧
        weight n (A.filter fun m => b < n-m ∧ n-m ≤ D) ≤ (2:ℝ)^(2*(J+1)) ∧
        ∀ p ∈ P, ∀ m ∈ insert n A, n-p < m → ∀ q : ℕ, q.Prime → q ∣ m →
          q ∣ n-p → m = n-b ∧ J*q < m-(n-p) := by
  obtain ⟨D,le,b,P,h⟩ := trap_intervals J C K
  obtain ⟨n,_,_,_,dn,r⟩ := h D le_rfl
  exact ⟨n,D,b,P,le.trans_lt dn,le,dn,r⟩

end Erdos460.LongReturnTrap
#print axioms Erdos460.LongReturnTrap.trap_intervals
#print axioms Erdos460.LongReturnTrap.trap
