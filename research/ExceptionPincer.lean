import research.CumulativeEscape
import research.SixReturns
import WeightedDivisorBudget

/-! Weighted exceptional-prime pincer, with a finite integer-height budget. -/

open Finset
namespace Erdos460.ExceptionPincer
open CumulativeEscape

private theorem supp {a D : ℕ} {E : Finset ℕ} :
    a ∈ supported E D ↔ a ∈ Icc 1 D ∧ ∀ q : ℕ, q.Prime → q ∣ a → q ∈ E := by
  classical
  exact mem_filter

theorem smooth_bill_euler (E : Finset ℕ) (D : ℕ) (pr : ∀ q ∈ E, Nat.Prime q) :
    (∑ a ∈ supported E D, 1 / (a:ℝ)) ≤ (∏ q ∈ E, ((q:ℝ)/((q:ℝ)-1))) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    have sub : supported ∅ D ⊆ {1} := by
      intro a ha
      by_contra h
      obtain ⟨p,hp,pa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by simpa using h)
      exact notMem_empty p ((supp.mp ha).2 p hp pa)
    have := sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => 1 / (a:ℝ))
      sub (by intros; positivity)
    simpa using this
  | @insert q E nq ih =>
    let F := supported (insert q E) D
    let U := F.filter (fun a => q ∣ a)
    have hq := (pr q (mem_insert_self _ _)).two_le
    have back : ∀ a ∈ U, a/q ∈ F := by
      intro a ha
      obtain ⟨h,d⟩ := mem_filter.mp ha
      obtain ⟨ran,fac⟩ := supp.mp h
      obtain ⟨lo,hi⟩ := mem_Icc.mp ran
      refine supp.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd lo d) (by omega),
        (Nat.div_le_self a q).trans hi⟩,?_⟩
      intro p hp div
      exact fac p hp (dvd_trans div (Nat.div_dvd_of_dvd d))
    have inj : Set.InjOn (fun a : ℕ => a/q) (U : Set ℕ) := by
      intro a ha b hb e
      change a/q = b/q at e
      have t := congrArg (fun x => q*x) e
      change q*(a/q) = q*(b/q) at t
      rwa [Nat.mul_div_cancel' (mem_filter.mp ha).2,Nat.mul_div_cancel' (mem_filter.mp hb).2] at t
    have scaled : (q:ℝ) * (∑ a ∈ U, 1 / (a:ℝ)) ≤ ∑ a ∈ F, 1 / (a:ℝ) := by
      rw [mul_sum]
      refine sum_le_sum_of_injOn (fun a => a/q) inj (image_subset_iff.mpr back) ?_ ?_
      · intro a ha
        have eq : (q:ℝ) * ((a/q : ℕ) : ℝ) = a := by
          exact_mod_cast Nat.mul_div_cancel' (mem_filter.mp ha).2
        have pos : 0 < a := (mem_Icc.mp (supp.mp (mem_filter.mp ha).1).1).1
        have v : 0 < a/q := (mem_Icc.mp (supp.mp (back a ha)).1).1
        rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        exact eq.le
      · intros; positivity
    have sub : F \ U ⊆ supported E D := by
      intro a ha
      obtain ⟨h,notu⟩ := mem_sdiff.mp ha
      refine supp.mpr ⟨(supp.mp h).1,?_⟩
      intro p hp d
      rcases mem_insert.mp ((supp.mp h).2 p hp d) with e | t
      · exact False.elim (notu (mem_filter.mpr ⟨h,e ▸ d⟩))
      · exact t
    have rest := (sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => 1 / (a:ℝ))
      sub (by intros; positivity)).trans (ih fun r hr => pr r (mem_insert_of_mem hr))
    have bal := sum_sdiff (f := fun a : ℕ => 1 / (a:ℝ)) (show U ⊆ F from filter_subset _ _)
    rw [Finset.prod_insert nq]
    change (∑ a ∈ F, 1 / (a:ℝ)) ≤ _
    have qpos : 0 < (q:ℝ) - 1 := by
      exact sub_pos.mpr (by exact_mod_cast (show 1 < q by omega))
    rw [div_mul_eq_mul_div₀]
    apply (le_div_iff₀ qpos).mpr
    have qrpos : 0 ≤ (q:ℝ) := by positivity
    have r := mul_le_mul_of_nonneg_left rest qrpos
    have qbal := congrArg (fun x : ℝ => (q:ℝ)*x) bal
    dsimp at qbal
    nlinarith [scaled, qbal, r]

theorem rough_cap_euler (n s D : ℕ) :
    weight n ((roughSet n).filter fun m => s < n-m ∧ n-m ≤ D) ≤
      (∏ q ∈ holes n s D, ((q:ℝ)/((q:ℝ)-1))) := by
  classical
  let T := (roughSet n).filter fun m => s < n-m ∧ n-m ≤ D
  have into : ∀ m ∈ T, n-m-s ∈ supported (holes n s D) D := by
    intro m hm
    obtain ⟨r,lo,hi⟩ := mem_filter.mp hm
    refine supp.mpr ⟨mem_Icc.mpr (by omega),?_⟩
    intro p hp d
    have l := Nat.le_of_dvd (show 0 < n-m-s by omega) d
    refine mem_holes.mpr ⟨hp,by omega,?_⟩
    intro ps
    have pm := Nat.dvd_sub ps d
    rw [show n-s-(n-m-s) = m by omega] at pm
    have rm : Rough m (n-m) := (mem_filter.mp r).2
    rcases rm with u | f
    · subst m; exact hp.not_dvd_one pm
    · have := f p hp pm; omega
  have inj : Set.InjOn (fun m : ℕ => n-m-s) (T : Set ℕ) := by
    intro a ha b hb e
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    change n-a-s = n-b-s at e
    omega
  apply le_trans _ (smooth_bill_euler (holes n s D) D (fun _ h => (mem_holes.mp h).1))
  unfold weight
  apply sum_le_sum_of_injOn _ inj (image_subset_iff.mpr into)
  · intro a ha
    have h := (mem_filter.mp ha).2.1
    exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < n-a-s by omega))
      (by exact_mod_cast Nat.sub_le (n-a) s)
  · intros; positivity



/-- Actual reciprocal weight rather than the number of exceptional primes. -/
theorem euler_cap_exp (E : Finset ℕ) (pr : ∀ q ∈ E, Nat.Prime q) :
    (∏ q ∈ E, ((q:ℝ)/((q:ℝ)-1))) ≤
      Real.exp (∑ q ∈ E, 1/((q:ℝ)-1)) := by
  have hp : ∀ q ∈ E, 0 < (q:ℝ)-1 := by
    intro q h
    exact sub_pos.mpr (by exact_mod_cast (show 1 < q from (pr q h).one_lt))
  calc
    _ = ∏ q ∈ E, (1+1/((q:ℝ)-1)) := by
      apply Finset.prod_congr rfl
      intro q h
      field_simp [ne_of_gt (hp q h)]
      <;> ring
    _ ≤ _ := SieveMoments.product_one_add_le_exp_sum E _
      (fun q h => div_nonneg (by norm_num) (hp q h).le)

/-- If rough mass is large, the weighted holes must pay for it. -/
theorem rough_cap_weighted (n s D : ℕ) :
    weight n ((roughSet n).filter fun m => s < n-m ∧ n-m ≤ D) ≤
      Real.exp (∑ q ∈ holes n s D, 1/((q:ℝ)-1)) :=
  (rough_cap_euler n s D).trans (euler_cap_exp _ (fun _ h => (mem_holes.mp h).1))

/-- Distinct present primes above a cutoff spend endpoint height. -/
theorem height_card {m Y K : ℕ} (hm : 0 < m) (hy : 1 < Y)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ Y ≤ p ∧ p ∣ m)
    (height : m ≤ Y^K) : P.card ≤ K := by
  have div : (∏ p ∈ P, p) ∣ m :=
    (WeightedDivisorBudget.prime_prod_dvd_iff P m (fun p h => (hp p h).1)).mpr
      (fun p h => (hp p h).2.2)
  have power : Y^P.card ≤ ∏ p ∈ P, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p h => (hp p h).2.1)
  have h := power.trans ((Nat.le_of_dvd hm div).trans height)
  exact (Nat.pow_le_pow_iff_right hy).mp h

/-- The inverse jaw: for any band of primes above Y, the reciprocal weight
of primes which do NOT divide the centre translate is at least its entire
prime mass minus K/Y, if the actual translate is at most Y^K. -/
theorem height_holes {m Y K : ℕ} (hm : 0 < m) (hy : 1 < Y)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ Y ≤ p)
    (height : m ≤ Y^K) :
    (∑ p ∈ P, 1/(p:ℝ)) - (K:ℝ)/(Y:ℝ) ≤
      ∑ p ∈ P.filter (fun p => ¬ p ∣ m), 1/(p:ℝ) := by
  classical
  let A := P.filter (fun p => p ∣ m)
  have hcard : A.card ≤ K := height_card hm hy A
    (fun p h => ⟨(hp p (mem_filter.mp h).1).1,
      (hp p (mem_filter.mp h).1).2, (mem_filter.mp h).2⟩) height
  have yR : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hmass : (∑ p ∈ A, 1/(p:ℝ)) ≤ (K:ℝ)/(Y:ℝ) := calc
    _ ≤ ∑ p ∈ A, (1/(Y:ℝ)) := by
      apply Finset.sum_le_sum
      intro p h
      exact one_div_le_one_div_of_le yR (by exact_mod_cast (hp p (mem_filter.mp h).1).2)
    _ = (A.card:ℝ)/(Y:ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard) yR.le
  have hsplit := Finset.sum_filter_add_sum_filter_not P (fun p => p ∣ m)
    (fun p => 1/(p:ℝ))
  change (∑ p ∈ A, 1/(p:ℝ)) + _ = _ at hsplit
  linarith

/-- Combine the same-endpoint height bill with SixReturns, rather than
subtracting unrelated bounds obtained on different subsequences. A bounded
full sum leaves an explicitly quantified residual of distant prime probes. -/
theorem height_distant_mass {n s D Y K : ℕ} {A P : Finset ℕ}
    (G : Greedy true n A) (hs : s ≤ 1) (lo : 3 ≤ D) (hi : s+D < n)
    (hy : 1 < Y)
    (hp : ∀ p ∈ P, p.Prime ∧ Y ≤ p ∧ 5 ≤ p ∧ p ≤ D)
    (height : n-s ≤ Y^K) :
    ((∑ p ∈ P, 1/(p:ℝ)) - (K:ℝ)/(Y:ℝ))/100 - weight n A - 102 ≤
      SixReturns.mass s (SixReturns.distant n s D A) := by
  classical
  have h := height_holes (show 0 < n-s by omega) hy P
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
  have e := SixReturns.ledger G hs lo hi
  linarith [h.trans (b.trans e)]

/-- The centered-zero prefix is exactly one selected offset in the anchored
convention, regardless of the later choices. -/
theorem zero_center_prefix {n D : ℕ} (hD : 2 ≤ D) (hn : D < n)
    (div : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ n)
    {A : Finset ℕ} (G : Greedy true n A) :
    A.filter (fun m => n-m ≤ D) = {n-1} := by
  classical
  have oneR : n-1 ∈ roughSet n := by
    unfold roughSet
    refine mem_filter.mpr ⟨mem_Ico.mpr (by omega), Or.inr ?_⟩
    intro p hp _
    have h := hp.two_le
    omega
  have oneA := rough_forced G oneR
  ext m
  constructor
  · intro h
    obtain ⟨ma,cut⟩ := mem_filter.mp h
    have ran := mem_Ico.mp (G.1.1 ma)
    by_contra ne
    have more : 2 ≤ n-m := by simp only [mem_singleton] at ne; omega
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n-m ≠ 1 by omega)
    have pn := div p hp ((Nat.le_of_dvd (by omega : 0 < n-m) hd).trans cut)
    have pm := Nat.dvd_sub pn hd
    rw [show n-(n-m)=m by omega] at pm
    exact selected_avoids_prime_of_dvd_n G ma hp pn pm
  · intro h
    rw [mem_singleton] at h
    subst m
    exact mem_filter.mpr ⟨oneA,by omega⟩

/-- An arbitrarily large reciprocal hole budget alone cannot force even
one additional unit of selected prefix mass. The endpoint can be arbitrarily
late; the cutoff is finite, not comparable to endpoint height. -/
theorem weighted_holes_not_enough (C : ℝ) (K : ℕ) :
    ∃ n D, K < n ∧ 2 ≤ D ∧ D < n ∧
      C < (∑ p ∈ holes n 2 D, 1/(p:ℝ)) ∧
      ∀ A : Finset ℕ, Greedy true n A →
        weight n (A.filter (fun m => n-m ≤ D)) = 1 ∧ n-2 ∉ A := by
  classical
  obtain ⟨Y,hY⟩ := oddPrimeSum_unbounded C
  let D := max 2 Y
  let n := (max K D + 1).factorial
  have hbig : max K D < n := by
    unfold n
    have h := Nat.self_le_factorial (max K D + 1)
    omega
  have dn : D < n := lt_of_le_of_lt (le_max_right _ _) hbig
  have d2 : 2 ≤ D := le_max_left _ _
  have div : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ n := by
    intro p hp pd
    exact Nat.dvd_factorial hp.pos (by omega : p ≤ max K D + 1)
  have sub : (Icc 3 Y).filter Nat.Prime ⊆ holes n 2 D := by
    intro p h
    obtain ⟨pc,hp⟩ := mem_filter.mp h
    have pr := mem_Icc.mp pc
    have pd : p ≤ D := pr.2.trans (le_max_right _ _)
    refine mem_holes.mpr ⟨hp,pd,?_⟩
    intro h2
    have dv := Nat.dvd_sub (div p hp pd) h2
    rw [show n-(n-2)=2 by omega] at dv
    have := Nat.le_of_dvd (by decide : 0 < 2) dv
    omega
  refine ⟨n,D,lt_of_le_of_lt (le_max_left _ _) hbig,d2,dn,
    hY.trans_le (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)),?_⟩
  intro A G
  have e := zero_center_prefix d2 dn div G
  constructor
  · rw [e,weight,sum_singleton,show n-(n-1)=1 by omega]
    norm_num
  · intro h
    have mem : n-2 ∈ A.filter (fun m => n-m ≤ D) :=
      mem_filter.mpr ⟨h,by omega⟩
    rw [e,mem_singleton] at mem
    omega

end Erdos460.ExceptionPincer

#print axioms Erdos460.ExceptionPincer.smooth_bill_euler
#print axioms Erdos460.ExceptionPincer.rough_cap_euler
#print axioms Erdos460.ExceptionPincer.euler_cap_exp
#print axioms Erdos460.ExceptionPincer.rough_cap_weighted
#print axioms Erdos460.ExceptionPincer.height_card
#print axioms Erdos460.ExceptionPincer.height_holes

#print axioms Erdos460.ExceptionPincer.zero_center_prefix
#print axioms Erdos460.ExceptionPincer.weighted_holes_not_enough

#print axioms Erdos460.ExceptionPincer.height_distant_mass
