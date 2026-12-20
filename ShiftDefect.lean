module
public import ProblemSpec
public import Oscillation

@[expose] public section
namespace Erdos460.ShiftDefect
open Finset ProblemSpec

/-- Exceptional primes in the shifted divisibility pattern. -/
def holes (Q D : ℕ) := (Icc 2 D).filter fun q => q.Prime ∧ ¬ q ∣ Q

noncomputable def mass (S : Finset ℕ) := ∑ p ∈ S, (1:ℝ)/p

/-- A rejected center cannot block its own prime translates. -/
theorem blocker {Q s p n : ℕ} {A : Finset ℕ} (g : Greedy true n A)
    (lo : Q ≤ n+s) (hi : n ≤ Q+s) (hne : n ≠ Q) (hc : Q ∉ A) (hp : p.Prime) (sp : s < p) (pq : p < Q)
    (miss : Q-p ∉ A) :
    ∃ q ∈ holes Q (s+p), q ∣ Q-p := by
  have obs : ∃ b, Q-p < b ∧ b ≤ n ∧ b ≠ Q ∧ ¬ Nat.Coprime (Q-p) b := by
    by_contra! h
    apply miss
    refine g.2.2 _ (mem_Ico.mpr ⟨by omega,by omega⟩) (fun _ => h _ (by omega) le_rfl (by omega)) ?_
    intro b hb hlt
    exact h b hlt (mem_Ico.mp (g.1.1 hb)).2.le (fun e => hc (e ▸ hb))
  obtain ⟨b,h1,h2,h3,h4⟩ := obs
  obtain ⟨q,hq,hd,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h4
  have gap := Nat.dvd_sub hb hd
  have le := Nat.le_of_dvd (show 0 < b-(Q-p) by omega) gap
  refine ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,by omega⟩,hq,?_⟩,hd⟩
  intro hQ
  have h := Nat.dvd_sub hQ hd
  rw [Nat.sub_sub_self pq.le] at h
  have e := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
  subst q
  have hpos : 0 < b-(Q-p)-p := by omega
  have := Nat.le_of_dvd hpos (Nat.dvd_sub gap (dvd_refl p))
  omega

/-- Charge by quotient, without guessing which earlier translate blocked.
A fixed residue class has at most one member per quotient. -/
theorem cost (Q s D : ℕ) (T : Finset ℕ)
    (h : ∀ p ∈ T, p < Q ∧ s+p ≤ D ∧ ∃ q ∈ holes Q (s+p), q ∣ Q-p) :
    (∑ p ∈ T, (1:ℝ)/((s+p:ℕ):ℝ)) ≤ mass (holes Q D) * mass (Icc 1 D) := by
  classical
  choose! q hq using fun p hp => (h p hp).2.2
  let f := fun p => (q p, (s+p)/q p)
  have spec (p : ℕ) (hp : p ∈ T) :
      q p ∈ holes Q D ∧ 0 < q p ∧ 1 ≤ (s+p)/q p ∧ (s+p)/q p ≤ D := by
    obtain ⟨hi,pr,nd⟩ := mem_filter.mp (hq p hp).1
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have hd := (h p hp).2.1
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu.trans hd⟩,pr,nd⟩,pr.pos,
      (Nat.le_div_iff_mul_le pr.pos).mpr (by simpa using hu), (Nat.div_le_self _ _).trans hd⟩
  have inj : Set.InjOn f (T : Set ℕ) := by
    intro x hx y hy he
    have e : q x = q y := congrArg Prod.fst he
    have ee : (s+x)/q x = (s+y)/q y := congrArg Prod.snd he
    have dx := (hq x hx).2
    have dy := (hq y hy).2
    rw [← e] at dy ee
    have modx : (s+x) % q x = (s+Q) % q x := by
      apply (Nat.modEq_iff_dvd' (by have := (h x hx).1; omega : s+x ≤ s+Q)).mpr
      rw [show s+Q-(s+x) = Q-x by omega]; exact dx
    have mody : (s+y) % q x = (s+Q) % q x := by
      apply (Nat.modEq_iff_dvd' (by have := (h y hy).1; omega : s+y ≤ s+Q)).mpr
      rw [show s+Q-(s+y) = Q-y by omega]; exact dy
    have a := Nat.mod_add_div (s+x) (q x)
    rw [modx,ee] at a
    have b := Nat.mod_add_div (s+y) (q x)
    rw [mody] at b
    omega
  have sub : T.image f ⊆ (holes Q D) ×ˢ (Icc 1 D) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨(spec p hp).1,mem_Icc.mpr (spec p hp).2.2⟩
  let w := fun z : ℕ × ℕ => (1:ℝ)/z.1 * (1/(z.2:ℝ))
  calc
    _ ≤ ∑ z ∈ (holes Q D) ×ˢ (Icc 1 D), w z := by
      apply sum_le_sum_of_injOn f inj sub
      · intro p hp
        obtain ⟨_,pos,lo,_⟩ := spec p hp
        change _ ≤ (1:ℝ)/↑(q p) * (1/↑((s+p)/q p))
        rw [div_mul_div_comm,one_mul]
        apply one_div_le_one_div_of_le
        · exact_mod_cast Nat.mul_pos pos lo
        · exact_mod_cast Nat.mul_div_le (s+p) (q p)
      · intros
        unfold w
        positivity
    _ = _ := by
      unfold w mass
      rw [Finset.sum_product, sum_mul]
      simp only [mul_sum]

def core (Q s : ℕ) (P : Finset ℕ) :=
  P.filter fun p => ∀ q ∈ holes Q (s+p), ¬ q ∣ Q-p

theorem shared {Q s D : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ s < p ∧ s+p ≤ D) (hd : D < Q)
    (n : ℕ) (A : Finset ℕ) (g : Greedy true n A)
    (lo : Q ≤ n+s) (hi : n ≤ Q+s) (hne : n ≠ Q) (hc : Q ∉ A) :
    (core Q s P).image (fun p => Q-p) ⊆ A := by
  intro m hm
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  obtain ⟨h,good⟩ := mem_filter.mp hp
  obtain ⟨pr,sp,le⟩ := hP p h
  by_contra miss
  obtain ⟨q,hq,d⟩ := blocker g lo hi hne hc pr sp (by omega) miss
  exact good q hq d

/-- One set of translates with a common lower bound throughout the window. -/
theorem transfer {Q s D : ℕ} (hd : D < Q)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ s < p ∧ s+p ≤ D) :
    mass P ≤ 2 * (weight (Q+s) ((core Q s P).image fun p => Q-p) +
      mass (holes Q D) * mass (Icc 1 D)) := by
  classical
  let U := core Q s P
  let T := P \ U
  let w := fun p : ℕ => (1:ℝ) / ((s+p:ℕ):ℝ)
  have hT : (∑ p ∈ T, w p) ≤ mass (holes Q D) * mass (Icc 1 D) := by
    apply cost
    intro p h
    obtain ⟨hp,miss⟩ := mem_sdiff.mp h
    obtain ⟨_,_,le⟩ := hP p hp
    refine ⟨by omega,le,?_⟩
    by_contra! hn
    exact miss (mem_filter.mpr ⟨hp,hn⟩)
  have lt (p : ℕ) (hp : p ∈ U) : p < Q := by
    have := (hP p (mem_filter.mp hp).1).2.2
    omega
  have inj : Set.InjOn (fun p => Q-p) (U : Set ℕ) := by
    intro x hx y hy he
    have := lt x hx
    have := lt y hy
    change Q-x = Q-y at he
    omega
  have hU : (∑ p ∈ U, w p) = weight (Q+s) (U.image fun p => Q-p) := by
    unfold weight
    rw [sum_image inj]
    exact sum_congr rfl fun p hp => by
      have := lt p hp
      rw [show Q+s-(Q-p) = s+p by omega]
  have split : (∑ p ∈ T, w p) + ∑ p ∈ U, w p = ∑ p ∈ P, w p :=
    sum_sdiff (show U ⊆ P from filter_subset _ _)
  refine le_trans (b := 2 * ∑ p ∈ P, w p) ?_ (by linarith)
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have h := (hP p hp).2.1
  have hp0 := (hP p hp).1.pos
  unfold w
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show s+p ≤ 2*p by omega)

private theorem mass_mono {S T : Finset ℕ} (h : S ⊆ T) : mass S ≤ mass T :=
  sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

/-- Uniform in the center and in every nearby endpoint except Q and Q+1.
The threshold depends only on the radius, the desired mass and the
allowed weighted exception budget. -/
theorem window (s : ℕ) (C E : ℝ) (he : 0 ≤ E) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ Q > D,
      mass (holes Q D) * mass (Icc 1 D) ≤ E →
      ∃ B : Finset ℕ,
        (∀ n, (n = Q ∨ n = Q+1) → ∀ A, Greedy true n A → Disjoint B A) ∧
        ∀ n : ℕ, Q ≤ n+s → n ≤ Q+s → n ≠ Q → n ≠ Q+1 →
        ∀ A : Finset ℕ, Greedy true n A → B ⊆ A ∧ C < weight n B ∧ C < weight n A ∧
          ∀ m ∈ B, (m ∈ roughSet n ↔ n < Q) := by
  classical
  let F := (Icc 3 s).filter Nat.Prime
  obtain ⟨y,hy⟩ := oddPrimeSum_unbounded (max (2*(C+E)+E) ((s:ℝ)*E) + mass F)
  let P := ((Icc 3 y).filter Nat.Prime) \ F
  have big : max (2*(C+E)+E) ((s:ℝ)*E) < mass P := by
    have sub : (Icc 3 y).filter Nat.Prime ⊆ P ∪ F := by
      intro p hp
      by_cases h : p ∈ F
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
    have h := mass_mono sub
    unfold mass at *
    rw [sum_union (show Disjoint P F from sdiff_disjoint)] at h
    linarith
  refine ⟨s+y+1,?_⟩
  intro D hd Q hQ err
  have info : ∀ p ∈ P, p.Prime ∧ s < p ∧ s+p ≤ D := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    obtain ⟨hi,pr⟩ := mem_filter.mp ha
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    exact ⟨pr,lt_of_not_ge (fun h => hb (mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,h⟩,pr⟩)),by omega⟩
  have frozen (q : ℕ) (hq : q.Prime) (le : q ≤ s) : q ∣ Q := by
    by_contra hn
    have sub : ({q} : Finset ℕ) ⊆ holes Q D := singleton_subset_iff.mpr
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,by omega⟩,hq,hn⟩)
    have e := mass_mono sub
    have f : (1:ℝ)/q ≤ mass (holes Q D) := by simpa [mass] using e
    have pos : (0:ℝ) < q := by exact_mod_cast hq.pos
    have nn : 0 ≤ mass (Icc 1 D) := sum_nonneg (by intros; positivity)
    have b := (mul_le_mul_of_nonneg_right f nn).trans err
    rw [one_div, inv_mul_le_iff₀ pos] at b
    have hPD : P ⊆ Icc 1 D := by
      intro p hp
      obtain ⟨pr,_,hle⟩ := info p hp
      exact mem_Icc.mpr ⟨pr.one_le,by omega⟩
    exact (lt_of_le_of_lt (le_max_right _ _) big).not_ge
      ((mass_mono hPD).trans (b.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le) he)))
  have hone : 1 ≤ mass (Icc 1 D) := by
    have h := mass_mono (show ({1} : Finset ℕ) ⊆ Icc 1 D from
      singleton_subset_iff.mpr (mem_Icc.mpr ⟨le_rfl,by omega⟩))
    simpa [mass] using h
  have exc : mass (holes Q D) ≤ E :=
    (le_mul_of_one_le_right (show 0 ≤ mass (holes Q D) from
      sum_nonneg (by intros; positivity)) hone).trans err
  let R := P \ holes Q D
  have infoR : ∀ p ∈ R, p.Prime ∧ s < p ∧ s+p ≤ D :=
    fun p hp => info p (mem_sdiff.mp hp).1
  have subP : P ⊆ R ∪ holes Q D := by
    intro p hp
    by_cases h : p ∈ holes Q D
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  have cmp : mass P ≤ mass R + mass (holes Q D) := by
    have e := mass_mono subP
    unfold mass at *
    rwa [sum_union (show Disjoint R (holes Q D) from sdiff_disjoint)] at e
  let B := (core Q s R).image fun p => Q-p
  have root (m : ℕ) (hm : m ∈ B) :
      ∃ p, p.Prime ∧ s < p ∧ p < Q ∧ p ∣ Q ∧ m = Q-p ∧
        ∀ q ∈ holes Q (s+p), ¬ q ∣ m := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨hr,havoid⟩ := mem_filter.mp hp
    obtain ⟨pr,sp,le⟩ := infoR p hr
    have pd : p ∣ Q := by
      by_contra h
      exact (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,by omega⟩,pr,h⟩)
    exact ⟨p,pr,sp,by omega,pd,rfl,havoid⟩
  have high : C < weight (Q+s) B := by
    have tr := transfer hQ R infoR
    have := lt_of_le_of_lt (le_max_left _ _) big
    unfold B
    linarith
  refine ⟨B,?_,?_⟩
  · intro n hn A g
    apply disjoint_left.mpr
    intro m hm ha
    obtain ⟨p,pr,_,_,pd,rfl,_⟩ := root m hm
    have bad := Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,pr,Nat.dvd_sub pd (dvd_refl p),pd⟩
    rcases hn with rfl | rfl
    · exact bad (g.2.1 _ ha rfl)
    · have hmem : Q ∈ A := by
        apply g.2.2 Q (mem_Ico.mpr ⟨by omega,by omega⟩)
        · intro _
          exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right Q)
        · intro b hb hlt
          have := (mem_Ico.mp (g.1.1 hb)).2
          omega
      have := pr.pos
      exact bad (g.1.2 ha hmem (by omega))
  intro n lo hi ne ne1 A g
  have hc : Q ∉ A := by
    intro h
    have hlt := (mem_Ico.mp (g.1.1 h)).2
    obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd (show n-Q ≠ 1 by omega)
    have le := Nat.le_of_dvd (show 0 < n-Q by omega) hdiv
    have dq := frozen q hq (by omega)
    have dn : q ∣ n := by simpa [Nat.sub_add_cancel hlt.le] using Nat.dvd_add hdiv dq
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,dq,dn⟩) (g.2.1 Q h rfl)
  have sub : B ⊆ A := shared infoR hQ n A g lo hi ne hc
  have high' : C < weight n B := by
    refine high.trans_le (sum_le_sum ?_)
    intro m hm
    have lt := (mem_Ico.mp (g.1.1 (sub hm))).2
    apply one_div_le_one_div_of_le
    · exact_mod_cast Nat.sub_pos_of_lt lt
    · exact_mod_cast Nat.sub_le_sub_right hi m
  refine ⟨sub,high',high'.trans_le (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)),?_⟩
  intro m hm
  obtain ⟨p,pr,sp,pq,pd,rfl,havoid⟩ := root m hm
  have pm := Nat.dvd_sub pd (dvd_refl p)
  constructor
  · intro hr
    have r : Rough (Q-p) (n-(Q-p)) := (mem_filter.mp hr).2
    have hne : Q-p ≠ 1 := fun e => pr.not_dvd_one (e ▸ pm)
    have := r.resolve_left hne p pr pm
    omega
  · intro hn
    refine mem_filter.mpr ⟨g.1.1 (sub hm), Or.inr ?_⟩
    intro q hq hdiv
    by_contra! hle
    have qd : q ∣ Q := by
      by_contra h
      exact havoid q (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,by omega⟩,hq,h⟩) hdiv
    have qp := Nat.dvd_sub qd hdiv
    rw [Nat.sub_sub_self pq.le] at qp
    have := (Nat.prime_dvd_prime_iff_eq hq pr).mp qp
    omega

end Erdos460.ShiftDefect
#print axioms Erdos460.ShiftDefect.blocker
#print axioms Erdos460.ShiftDefect.cost
#print axioms Erdos460.ShiftDefect.shared
#print axioms Erdos460.ShiftDefect.transfer
#print axioms Erdos460.ShiftDefect.window
