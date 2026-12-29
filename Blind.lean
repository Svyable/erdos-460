-- SPDX-License-Identifier: MIT
import PrimeTail
open Finset Erdos460.ForcedDescent
open scoped Classical
noncomputable section
set_option autoImplicit false
namespace Erdos460.WheelTest

def rough (n x : ℕ) := (Ioc 0 x).filter (Forced n)
def clear (n z d : ℕ) := ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ n-d
def live (n z x : ℕ) := (Ioc 0 x).filter fun d =>
  clear n z d ∧ ∀ p : ℕ, p.Prime → 7*p ≤ d → ¬ p ∣ n-d
def slots (n z x : ℕ) := (Ioc 0 x).filter fun d =>
  clear n z d ∧ ∃ p : ℕ, p.Prime ∧ p ≤ d ∧ d < 7*p ∧ p ∣ n-d

/-- Charge each threatened offset only once, including when several primes hit it. -/
def net (n z x : ℕ) := total (live n z x) - total (slots n z x)

theorem charge {n x z : ℕ} (hx : x < n) {P : Finset ℕ}
    (hit : P ⊆ slots n z x) (dead : Disjoint P (live n z x)) :
    net n z x + total P ≤ total (rough n x) := by
  have sub : live n z x ⊆ rough n x ∪ (slots n z x \ P) := by
    intro d hd
    obtain ⟨a,b,c⟩ := mem_filter.mp hd
    obtain ⟨pos,le⟩ := mem_Ioc.mp a
    apply mem_union.mpr
    by_cases f : Forced n d
    · exact Or.inl (mem_filter.mpr ⟨a,f⟩)
    have bad : ∃ r, 2 ≤ r ∧ r ≤ d ∧ r ∣ n-d := by
      by_contra! hh
      exact f ⟨pos,le.trans_lt hx,hh⟩
    obtain ⟨r,hr,l,dv⟩ := bad
    obtain ⟨p,hp,hpr⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
    have div := hpr.trans dv
    exact Or.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨a,b,p,hp,(Nat.le_of_dvd (by omega) hpr).trans l,
      lt_of_not_ge (fun h => c p hp h div),div⟩,fun h => disjoint_left.mp dead h hd⟩)
  have ub := cover sub
  have eq : total (slots n z x \ P) + total P = total (slots n z x) :=
    sum_sdiff hit
  unfold net
  linarith

/-- Small primes except q belong to the anchor. Dividing by q preserves eligibility. -/
theorem early {D n q : ℕ} (hq : q.Prime)
    (h : ∀ p : ℕ, p.Prime → p ≤ D → p ≠ q → p ∣ n) :
    total (rough n D) ≤ 2 := by
  let S := (Ioc 0 D).filter fun d => ∀ p ∈ d.primeFactors, p = q
  have sub : rough n D ⊆ S := by
    intro d hd
    obtain ⟨a,f⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨a,fun p hp => ?_⟩
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have l := Nat.le_of_dvd f.1 dv
    by_contra ne
    exact f.2.2 p pr.two_le l (Nat.dvd_sub (h p pr (l.trans (mem_Ioc.mp a).2) ne) dv)
  have split : S ⊆ {1} ∪ S.image (q * ·) := by
    intro d hd
    obtain ⟨a,f⟩ := mem_filter.mp hd
    obtain ⟨pos,le⟩ := mem_Ioc.mp a
    apply mem_union.mpr
    by_cases e : d = 1
    · exact Or.inl (mem_singleton.mpr e)
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd e
    have := f p (Nat.mem_primeFactors.mpr ⟨hp,dv,pos.ne'⟩)
    subst p
    obtain ⟨u,rfl⟩ := dv
    refine Or.inr (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left pos,
      (Nat.le_mul_of_pos_left u hq.pos).trans le⟩,?_⟩,rfl⟩)
    intro r hr
    obtain ⟨pr,du,_⟩ := Nat.mem_primeFactors.mp hr
    exact f r (Nat.mem_primeFactors.mpr ⟨pr,dvd_mul_of_dvd_right du _,pos.ne'⟩)
  have b := cover split
  rw [scale S hq.pos, show total {1} = 1 by simp [total,wt]] at b
  have half : wt q ≤ 1/2 := by
    rw [wt, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hq.two_le)
  have zero : 0 ≤ total S := sum_nonneg fun i _ => nn i
  linarith [mul_le_mul_of_nonneg_right half zero,mono sub]

theorem high {n M Y : ℕ} (positive : 0 < M) (lt : Y < n)
    (h : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ n+M) :
    total (primes M Y) ≤ total (rough n Y) := by
  let S := primes M Y
  have sub : S ⊆ (rough n Y).image (· + M) := by
    intro p hp
    obtain ⟨a,pr⟩ := mem_filter.mp hp
    obtain ⟨l,u⟩ := mem_Ioc.mp a
    refine mem_image.mpr ⟨p-M,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,
      by omega,by omega,?_⟩,by omega⟩
    intro r lo hi dv
    obtain ⟨s,ps,sr⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
    have dp : s ∣ p := by
      have g := Nat.dvd_sub (h s ps ((Nat.le_of_dvd (by omega) sr).trans (by omega))) (sr.trans dv)
      rwa [show n+M-(n-(p-M)) = p by omega] at g
    have same := (Nat.prime_dvd_prime_iff_eq ps pr).mp dp
    have := Nat.le_of_dvd (by omega) sr
    omega
  refine (mono sub).trans ?_
  unfold total
  rw [sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
  refine sum_le_sum fun i hi => ?_
  have pos := (mem_Ioc.mp (mem_filter.mp hi).1).1
  exact inv_anti₀ (by exact_mod_cast pos) (by exact_mod_cast Nat.le_add_right i M)

theorem residue (q b : ℕ) (hq : q.Prime) :
    ∃ D ≥ 7*q, ∃ t < q, ∃ P : Finset ℕ, (b : ℚ) < total P ∧
      ∀ p ∈ P, p.Prime ∧ 7*q < p ∧ p ≤ D ∧ p % q = t := by
  obtain ⟨D,hd,w⟩ := prime_tail (7*q) (q*b+1)
  let S := primes (7*q) D
  let F := fun t => S.filter (fun p => p % q = t)
  have cov : S ⊆ (range q).biUnion F := fun p hp =>
    mem_biUnion.mpr ⟨p%q,mem_range.mpr (Nat.mod_lt p hq.pos),mem_filter.mpr ⟨hp,rfl⟩⟩
  have hh : ∃ t ∈ range q, (b : ℚ) < total (F t) := by
    by_contra! small
    have g := (mono cov).trans (union_total (range q) F)
    have l := g.trans (sum_le_sum small)
    rw [sum_const,card_range,nsmul_eq_mul] at l
    push_cast at w
    change _ ≤ total S at w
    linarith
  obtain ⟨t,ht,h⟩ := hh
  refine ⟨D,hd,t,mem_range.mp ht,F t,h,fun p hp => ?_⟩
  obtain ⟨a,c⟩ := mem_filter.mp hp
  obtain ⟨g,pr⟩ := mem_filter.mp a
  exact ⟨pr,(mem_Ioc.mp g).1,(mem_Ioc.mp g).2,c⟩

theorem period (D q t : ℕ) (hq : q.Prime) (ht : t < q) :
    ∃ M : ℕ, (M+t) % q = 0 ∧ ∀ p : ℕ, p.Prime → p ≤ D → p ≠ q → p ∣ M := by
  let S := (primes 0 D).erase q
  have co : q.Coprime (∏ i ∈ S, i) := by
    have aux : ∀ T : Finset ℕ, T ⊆ S → q.Coprime (∏ i ∈ T, i) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        intro sub
        obtain ⟨ne,mem⟩ := mem_erase.mp (sub (mem_insert_self a T))
        rw [prod_insert ha]
        refine Nat.Coprime.mul_right (hq.coprime_iff_not_dvd.mpr ?_) (ih (fun i hi => sub (mem_insert_of_mem hi)))
        exact fun dv => ne ((Nat.prime_dvd_prime_iff_eq hq (mem_filter.mp mem).2).mp dv).symm
    exact aux S (Subset.refl _)
  obtain ⟨M,hm,hm'⟩ := Nat.chineseRemainder co (q-t) 0
  refine ⟨M,?_,fun p hp le ne => ?_⟩
  · have hh := hm.add_right t
    rw [Nat.sub_add_cancel ht.le] at hh
    exact (show (M+t) % q = q % q from hh).trans (Nat.mod_self _)
  · exact (dvd_prod_of_mem (fun i : ℕ => i) (show p ∈ S from mem_erase.mpr
      ⟨ne,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,le⟩,hp⟩⟩)).trans (Nat.modEq_zero_iff_dvd.mp hm')

theorem crossing (n D Y b : ℕ) (lo : total (rough n D) ≤ (b : ℚ))
    (hi : (b : ℚ) < total (rough n Y)) :
    ∃ x ≤ Y, D < x ∧ (b : ℚ) < total (rough n x) ∧ total (rough n x) ≤ (b : ℚ)+1 := by
  have ex : ∃ j, (b : ℚ) < total (rough n j) := ⟨Y,hi⟩
  let x := Nat.find ex
  have h : (b : ℚ) < total (rough n x) := Nat.find_spec ex
  have lt : D < x := by
    by_contra! he
    exact h.not_ge ((mono (filter_subset_filter _ (Ioc_subset_Ioc_right he))).trans lo)
  refine ⟨x,Nat.find_min' ex hi,lt,h,?_⟩
  have last : total (rough n (x-1)) ≤ (b : ℚ) :=
    le_of_not_gt (Nat.find_min ex (show x-1 < x by omega))
  have sub : rough n x ⊆ rough n (x-1) ∪ {x} := by
    intro i hi'
    simp only [rough,mem_filter,mem_Ioc,mem_union,mem_singleton] at hi' ⊢
    grind
  have h1 : total {x} ≤ 1 := by
    rw [total,sum_singleton,wt,inv_le_one₀ (by exact_mod_cast (show 0 < x by omega))]
    exact_mod_cast (show 1 ≤ x by omega)
  exact (cover sub).trans (add_le_add last h1)

/-- Even the once-per-offset score can be arbitrarily negative on a prefix
with arbitrarily large forced mass. All smaller fixed wheels fail together. -/
theorem blind (Z B N : ℕ) :
    ∃ n ≥ N, ∃ x < n, (B : ℚ) < total (rough n x) ∧
      ∀ z ≤ Z, net n z x < -(B : ℚ) := by
  obtain ⟨q,gq,hq⟩ := Nat.exists_infinite_primes (Z+2)
  obtain ⟨D,hD,t,ht,P,hP,rows⟩ := residue q (2*B+4) hq
  obtain ⟨M,hM,base⟩ := period D q t hq ht
  obtain ⟨Y,hY,many⟩ := prime_tail (M+D+N) (B+3)
  let n := (Y+M+N+D+1)*Nat.factorial Y - M
  have big : Y+M+N+D+1 ≤ (Y+M+N+D+1)*Nat.factorial Y :=
    Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have e : n+M = (Y+M+N+D+1)*Nat.factorial Y := by unfold n; omega
  have yn : Y < n := by omega
  have dy : D ≤ Y := by omega
  have per : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ n+M := by
    intro p hp le
    rw [e]
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos le) _
  have anchor : ∀ p : ℕ, p.Prime → p ≤ D → p ≠ q → p ∣ n := by
    intro p hp le ne
    have r := Nat.dvd_sub (per p hp (le.trans dy)) (base p hp le ne)
    rwa [Nat.add_sub_cancel] at r
  have positive : 0 < M := by
    by_contra! h
    have em : M = 0 := by omega
    rw [em, zero_add, Nat.mod_eq_of_lt ht] at hM
    have empty : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨pr,lb,_,eq⟩ := rows p hp
      have dv := Nat.dvd_of_mod_eq_zero (eq.trans hM)
      have same := (Nat.prime_dvd_prime_iff_eq hq pr).mp dv
      have := hq.pos
      omega
    rw [empty,total,sum_empty] at hP
    exact (Nat.cast_nonneg _).not_gt hP
  have hi : ((B+2 : ℕ) : ℚ) < total (rough n Y) := by
    refine lt_of_lt_of_le ?_ (high positive yn per)
    have h : primes (M+D+N) Y ⊆ primes M Y := by
      intro p hp
      simp only [primes,mem_filter,mem_Ioc] at hp ⊢
      exact ⟨⟨by omega,hp.1.2⟩,hp.2⟩
    refine lt_of_lt_of_le ?_ (many.trans (mono h))
    exact_mod_cast (show B+2 < B+3 by omega)
  have lo := early hq anchor
  obtain ⟨x,xy,dx,l,u⟩ := crossing n D Y (B+2) (by push_cast; linarith [Nat.cast_nonneg (α := ℚ) B]) hi
  push_cast at l u hP
  refine ⟨n,by omega,x,by omega,by linarith,fun z hz => ?_⟩
  have hit : P ⊆ slots n z x := by
    intro p hp
    obtain ⟨pr,lb,ub,_⟩ := rows p hp
    have pd := anchor p pr ub (by omega)
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,by omega⟩,?_,p,pr,le_rfl,
      by have := pr.pos; omega,Nat.dvd_sub pd (dvd_refl p)⟩
    intro r hr le dv
    have rd := anchor r hr (by omega) (by omega)
    have rp := Nat.dvd_sub rd dv
    rw [show n-(n-p) = p by omega] at rp
    have := (Nat.prime_dvd_prime_iff_eq hr pr).mp rp
    omega
  have dead : Disjoint P (live n z x) := by
    refine disjoint_left.mpr fun p hp hl => ?_
    obtain ⟨pr,lb,ub,eq⟩ := rows p hp
    have qm : q ∣ M+p := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod,eq]; rw [Nat.add_mod, Nat.mod_eq_of_lt ht] at hM
      exact hM
    have div := Nat.dvd_sub (per q hq (by omega)) qm
    rw [show n+M-(M+p) = n-p by omega] at div
    exact (mem_filter.mp hl).2.2 q hq lb.le div
  linarith [charge (xy.trans_lt yn) hit dead]

end Erdos460.WheelTest
