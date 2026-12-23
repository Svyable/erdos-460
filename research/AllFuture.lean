import research.FutureBudget
import research.IntervalTrap

open Finset
namespace Erdos460.LongReturnTrap
open PowerWindow SixReturns HeightCharge CumulativeEscape

set_option maxHeartbeats 1800000 in
/-- Every possible later link arrives late. Even with repetitions the
total reciprocal weight of all its destinations can be made tiny. -/
theorem all_future (C : ℝ) (B K : ℕ) :
    ∃ n D Z : ℕ, K < D ∧ D ≤ Z ∧ B*D ≤ Z ∧ Z < n ∧ 2 ∣ n ∧
      ∀ A, Greedy true n A →
        weight n (A.filter fun m => 26 < n-m ∧ n-m ≤ Z) ≤ (2:ℝ)^26 ∧
        ∃ U : Finset ℕ, C < mass 0 U ∧
          (∀ T, U ⊆ live false n 0 D T A) ∧
          (∀ p ∈ U, (∃ q : ℕ, q.Prime ∧ Z < q ∧ q ∣ n-p ∧ Later n 0 p q A) ∧
            ∀ m ∈ future n p A, Z < n-m) ∧
          (B:ℝ) * (∑ p ∈ U, weight n (future n p A)) ≤ 1 := by
  classical
  obtain ⟨P,t,b,pos,lb,odd,data,big⟩ := rich (by decide : 2 ≤ 26) (by decide) (C+2^26)
  let D := K+26+P.sup id
  have kd : K < D := by unfold D; omega
  have ld : 26 ≤ D := by unfold D; omega
  have pd : ∀ p ∈ P, p ≤ D := by
    intro p hp
    have u : p ≤ P.sup id := Finset.le_sup (f := id) hp
    unfold D; omega
  let H := 4*2^(D+1)
  let Z := 2^(H*(P.card*B)) + B*D + D + D*4^D
  have room : 2^(H*(P.card*B)) ≤ Z := by unfold Z; omega
  have dz : D+D*4^D ≤ Z := Nat.add_le_add (Nat.le_add_left _ _) le_rfl
  have bz : B*D ≤ Z := by
    have nn : 0 ≤ (2:ℕ)^(H*(P.card*B)) := Nat.zero_le _
    unfold Z
    omega
  have zp : 0 < Z := by omega
  let Y := Z*2^(D+1)
  have zy : Z ≤ Y := Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨f,fr⟩ := fresh Z D zp
  have yk : Y ≤ 4^Y := (show Y < 2^Y from Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_left (by decide) _)
  obtain ⟨n,kn,bound,zn,ev,small,high,extra⟩ :=
    liftExtra (t := t) lb odd (by omega : 26 ≤ Z) (by decide) (4^Y) Y zy yk f
  have dn : D < n := by omega
  have size : n ≤ 2^(H*Z) := by
    have e : H*Z = 2*Y+2*Y := by unfold H Y; ring
    have h : 4 ≤ 4^Y := Nat.le_self_pow (by omega) _
    rw [e,pow_add,pow_mul,show (2:ℕ)^2=4 by decide]
    nlinarith only [bound,h]
  have rough : n-b ∈ roughSet n := by
    refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),Or.inr ?_⟩
    intro q hq d
    by_contra lo
    rcases small q hq (by omega) with u | e
    · exact u.1 d
    · subst q; omega
  refine ⟨n,D,Z,kd,by omega,bz,zn,ev,?_⟩
  intro A G
  have hb := rough_forced G rough
  have cap : weight n (A.filter fun m => b < n-m ∧ n-m ≤ Z) ≤ (2:ℝ)^26 := by
    have sub : holes n b Z ⊆ Icc 1 26 := by
      intro q hq
      obtain ⟨pr,l,m⟩ := mem_holes.mp hq
      exact mem_Icc.mpr ⟨pr.one_le,le_of_not_gt fun u => m (high q pr u l)⟩
    have c : (holes n b Z).card ≤ 26 := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card sub
    exact (selected_cap G hb).trans (pow_le_pow_right₀ (by norm_num) c)
  constructor
  · apply le_trans _ cap
    unfold weight
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro m hm
    obtain ⟨ha,h⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨ha,by omega⟩
  let S := P.filter fun p => n-p ∈ A
  let U := P \ S
  have paid : (∑ p ∈ S, 1/(p:ℝ)) ≤ (2:ℝ)^26 := by
    apply le_trans _ cap
    let g := fun p => n-p
    have inj : Set.InjOn g (S : Set ℕ) := by
      intro a ha c hc e
      have := pd a (mem_filter.mp ha).1
      have := pd c (mem_filter.mp hc).1
      unfold g at e
      omega
    unfold weight
    apply sum_le_sum_of_injOn g inj
    · apply image_subset_iff.mpr
      intro p hp
      obtain ⟨r,u⟩ := mem_filter.mp hp
      have := (data p r).2.1
      have := pd p r
      exact mem_filter.mpr ⟨u,by unfold g; omega⟩
    · intro p hp
      have := pd p (mem_filter.mp hp).1
      rw [show n-g p = p by unfold g; omega]
    · intros; positivity
  have cost : C < mass 0 U := by
    have a := sum_sdiff (f := fun p : ℕ => 1/(p:ℝ)) (show S ⊆ P from filter_subset _ _)
    simp only [mass,zero_add,U]
    linarith
  have own : ∀ p ∈ P, ∀ m ∈ insert n A, ∀ q : ℕ, q.Prime → q ∣ m → q ∣ n-p →
      q ≤ Z → m = n-b ∧ 12*q < m-(n-p) := by
    intro p hp m hm q hq qm qx qz
    obtain ⟨pr,l,d,pt⟩ := data p hp
    have dp := pd p hp
    have ql : 26 < q := by
      by_contra lo
      have c := (Nat.modEq_iff_dvd' (by omega : p ≤ n)).mpr qx
      rcases small q hq (by omega) with h | e
      · exact h.2 (c.symm.trans (pt q hq (by omega)))
      · subst q
        have z : 2 ∣ p := by omega
        have := (pr.dvd_iff_eq (by decide : 2 ≠ 1)).mp z
        omega
    have qb := high q hq ql qz
    have eq : m = n-b := by
      rcases mem_insert.mp hm with e | h
      · subst m
        exact False.elim (selected_avoids_prime_of_dvd_n G hb hq qm qb)
      · by_contra ne
        exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,qm,qb⟩ (G.1.2 h hb ne)
    have cop : Nat.Coprime 26 q := by
      apply Nat.Coprime.symm
      exact hq.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by decide : 0 < 26) h; omega
    have dl : 26 ∣ m-(n-p) := by rw [show m-(n-p)=p-b by omega]; exact d
    have v := Nat.le_of_dvd (by omega : 0 < m-(n-p))
      (cop.mul_dvd_of_dvd_of_dvd dl (Nat.dvd_sub qm qx))
    exact ⟨eq,by omega⟩
  have large : ∀ p ∈ U, ∀ m ∈ A, m < n-p → ∀ q : ℕ, q.Prime → q ∣ m → q ∣ n-p → Z < q := by
    intro p hp m hm lt q hq d u
    by_contra! le
    have := (own p (mem_sdiff.mp hp).1 m (mem_insert_of_mem hm) q hq d u le).2
    omega
  have later : ∀ p ∈ U, ∃ q : ℕ, q.Prime ∧ Z < q ∧ q ∣ n-p ∧ Later n 0 p q A := by
    intro p hp
    obtain ⟨r,u⟩ := mem_sdiff.mp hp
    have dp := pd p r
    have pl := (data p r).2.1
    obtain ⟨q,pr,z,y,eq⟩ := fr p dp
    have c := extra q pr z y
    rw [eq] at c
    have a : q ∣ n-p := c.symm.dvd'
    have qn := Nat.le_of_dvd (by omega : 0 < n-p) a
    have miss : ¬ q ∣ n := by
      intro h
      have v := Nat.dvd_sub h a
      rw [show n-(n-p)=p by omega] at v
      have := Nat.le_of_dvd (by omega : 0 < p) v
      omega
    obtain ⟨m,hm,d⟩ := prime_used G pr (by omega) (fun _ => miss)
    have mn := (mem_Ico.mp (G.1.1 hm)).2
    have lt : m < n-p := by
      have ne : n-p ≠ m := fun e => u (mem_filter.mpr ⟨r,e.symm ▸ hm⟩)
      by_contra bad
      have := Nat.le_of_dvd (by omega : 0 < m-(n-p)) (Nat.dvd_sub d a)
      omega
    refine ⟨q,pr,z,a,m,mem_sdiff.mpr ⟨hm,?_⟩,by omega,d⟩
    intro h
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub a d)
    rcases (mem_filter.mp h).2 with e | t
    · rw [e] at d; exact pr.not_dvd_one d
    · have := t q pr d; omega
  refine ⟨U,cost,?_,?_,?_⟩
  · intro T p hp
    obtain ⟨q,pr,z,d,l⟩ := later p hp
    obtain ⟨r,u⟩ := mem_sdiff.mp hp
    have dp := pd p r
    obtain ⟨pp,pl,_⟩ := data p r
    have miss : ¬ p ∣ n := by
      intro a
      have v := Nat.dvd_sub a (high p pp pl (by omega))
      rw [show n-(n-b)=b by omega] at v
      have := Nat.le_of_dvd pos v
      omega
    apply mem_filter.mpr
    refine ⟨?_,q,⟨Nat.mem_primeFactors.mpr ⟨pr,by simpa using d,by omega⟩,Or.inl (by omega)⟩,Or.inl l⟩
    simp only [HeightCharge.residual,outside,mem_filter,zero_add]
    refine ⟨⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega),pp,by simpa using miss⟩,
      fun e => u (mem_filter.mpr ⟨r,e⟩),?_⟩,?_⟩
    · intro w hw near
      have pw : w.Prime := by
        rcases mem_insert.mp hw with e | h
        · subst w; decide
        · exact (mem_filter.mp h).2.1
      obtain ⟨m,hm,wm,j,hj,t'⟩ := near
      have mn : m ≤ n := by
        rcases mem_insert.mp hm with e | h
        · omega
        · exact (mem_Ico.mp (G.1.1 h)).2.le
      have jh : 1 ≤ j ∧ j ≤ 6 := mem_Icc.mp hj
      have wp := pw.pos
      have jp : 0 < j := by omega
      have mul : 0 < 2*j*w := by positivity
      have eq : m-(n-p) = 2*j*w := by omega
      have a : w ∣ m-(n-p) := by rw [eq]; exact dvd_mul_left _ _
      have c := Nat.dvd_sub wm a
      rw [show m-(m-(n-p)) = n-p by omega] at c
      have := Nat.le_of_dvd (by omega : 0 < m-(n-p)) a
      have g := (own p r m hm w pw wm c (by omega)).2
      have := Nat.mul_le_mul_right w (show 2*j ≤ 12 by omega)
      omega
    · rintro ⟨m,hm,lt,w,hw,wd,c⟩
      have g := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub (Nat.mem_primeFactors.mp hw).2.1 wd)
      have mq : m ≤ n := by
        rcases mem_insert.mp hm with e | h
        · omega
        · exact (mem_Ico.mp (G.1.1 h)).2.le
      exact below_horizon (D := D) hw (by omega) (by omega) c
  · intro p hp
    refine ⟨later p hp,?_⟩
    intro m hm
    obtain ⟨a,l⟩ := mem_filter.mp hm
    unfold Link at l
    rw [zero_add] at l
    obtain ⟨q,pr,d,v⟩ := Nat.Prime.not_coprime_iff_dvd.mp l.2
    have := large p hp m a l.1 q pr d v
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt l.1) (Nat.dvd_sub v d)
    omega
  · by_cases e : P.card = 0
    · have : U = ∅ := by unfold U; rw [card_eq_zero.mp e]; simp
      rw [this,sum_empty,mul_zero]; norm_num
    have pc : 0 < (P.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero e
    apply le_of_mul_le_mul_left _ pc
    rw [← mul_assoc, mul_sum, mul_one]
    calc
      _ ≤ ∑ _p ∈ U, (1:ℝ) := by
        apply sum_le_sum
        intro p hp
        have := pd p (mem_sdiff.mp hp).1
        have a := fan G (by omega : p < n) zp (by unfold H; positivity) size room (large p hp)
        rwa [Nat.cast_mul] at a
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast card_le_card (show U ⊆ P from sdiff_subset)

end Erdos460.LongReturnTrap
#print axioms Erdos460.LongReturnTrap.all_future
