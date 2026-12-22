import research.ExceptionPincer

/-! Elementary prime-band supply for the moving-cutoff pincer. -/
open Finset
namespace Erdos460.ExceptionPincer

noncomputable def oddEuler (J : ℕ) : ℝ :=
  ∏ j ∈ range J, (2*(j:ℝ)+3)/(2*(j:ℝ)+2)

theorem oddEuler_nonneg (J : ℕ) : 0 ≤ oddEuler J := by
  unfold oddEuler
  exact prod_nonneg (fun _ _ => by positivity)

/-- The odd product has a telescoping square bound. -/
theorem oddEuler_sq (J : ℕ) : oddEuler J ^ 2 ≤ 2*(J:ℝ)+1 := by
  induction J with
  | zero => norm_num [oddEuler]
  | succ j ih =>
    have e : oddEuler (j+1) = oddEuler j * ((2*(j:ℝ)+3)/(2*(j:ℝ)+2)) := by
      unfold oddEuler
      rw [prod_range_succ]
    rw [e, mul_pow]
    push_cast
    apply (mul_le_mul_of_nonneg_right ih (sq_nonneg _)).trans
    have hp : 0 < 2*(j:ℝ)+2 := by positivity
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    nlinarith [show 0 ≤ (j:ℝ) by positivity]

/-- Small primes cost at most the square root of a linear budget.
This deliberately uses no prime number theorem. -/
theorem small_euler_sq (E : Finset ℕ) (Y : ℕ)
    (hE : ∀ p ∈ E, p.Prime ∧ p ≤ Y) :
    (∏ p ∈ E, (p:ℝ)/((p:ℝ)-1))^2 ≤ 4*((Y:ℝ)+1) := by
  classical
  let J := Y/2
  let O := (range J).image (fun j => 2*j+3)
  have no2 : 2 ∉ O := by
    intro h
    obtain ⟨j,_,e⟩ := mem_image.mp h
    omega
  have sub : E ⊆ insert 2 O := by
    intro p h
    obtain ⟨pr,up⟩ := hE p h
    rcases pr.eq_two_or_odd with e | e
    · exact mem_insert.mpr (Or.inl e)
    have lower := pr.two_le
    apply mem_insert.mpr
    right
    refine mem_image.mpr ⟨(p-3)/2,mem_range.mpr (by unfold J; omega),by omega⟩
  have bound : (∏ p ∈ E, (p:ℝ)/((p:ℝ)-1)) ≤
      ∏ p ∈ insert 2 O, (p:ℝ)/((p:ℝ)-1) := by
    apply prod_le_prod_of_subset_of_one_le₀ sub
    · intro p hp
      have hr : 1 < (p:ℝ) := by exact_mod_cast (hE p hp).1.one_lt
      positivity
    intro p hp _
    have h : 2 ≤ p := by
      rcases mem_insert.mp hp with rfl | mem
      · decide
      · obtain ⟨j,_,e⟩ := mem_image.mp mem
        omega
    have hr : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
    exact (le_div_iff₀ (sub_pos.mpr hr)).mpr (by linarith)
  have eq : (∏ p ∈ insert 2 O, (p:ℝ)/((p:ℝ)-1)) = 2 * oddEuler J := by
    rw [prod_insert no2]
    have inner : (∏ p ∈ O, (p:ℝ)/((p:ℝ)-1)) = oddEuler J := by
      unfold O oddEuler
      rw [prod_image (fun j _ k _ e => by omega)]
      apply prod_congr rfl
      intro j _
      push_cast
      congr 1
      ring
    rw [inner]
    norm_num
  rw [eq] at bound
  have pos : 0 ≤ ∏ p ∈ E, (p:ℝ)/((p:ℝ)-1) := by
    apply prod_nonneg
    intro p hp
    have hr : 1 < (p:ℝ) := by exact_mod_cast (hE p hp).1.one_lt
    positivity
  have sq := pow_le_pow_left₀ pos bound 2
  have odd := oddEuler_sq J
  have jl : 2*(J:ℝ) ≤ (Y:ℝ) := by
    exact_mod_cast (show 2*J ≤ Y by unfold J; omega)
  nlinarith [sq,odd,jl]


/-- A finite, elementary lower supply of prime reciprocal mass, written
without logarithms or asymptotics. -/
theorem harmonic_band (D Y : ℕ) :
    (∑ a ∈ Icc 1 D, 1/(a:ℝ))^2 ≤
      4*((Y:ℝ)+1)*Real.exp (4*∑ p ∈ ((Icc 2 D).filter Nat.Prime).filter (fun p => Y < p), 1/(p:ℝ)) := by
  classical
  let P := (Icc 2 D).filter Nat.Prime
  let S := P.filter (fun p => p ≤ Y)
  let T := P.filter (fun p => Y < p)
  let f := fun p : ℕ => (p:ℝ)/((p:ℝ)-1)
  have pr : ∀ p ∈ P, p.Prime := fun _ h => (mem_filter.mp h).2
  have eq : CumulativeEscape.supported P D = Icc 1 D := by
    ext a
    constructor
    · intro h
      unfold CumulativeEscape.supported at h
      exact (mem_filter.mp h).1
    · intro h
      unfold CumulativeEscape.supported
      refine mem_filter.mpr ⟨h,?_⟩
      intro q hq div
      have r := mem_Icc.mp h
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,(Nat.le_of_dvd r.1 div).trans r.2⟩,hq⟩
  have supply : (∑ a ∈ Icc 1 D, 1/(a:ℝ)) ≤ ∏ p ∈ P, f p := by
    rw [← eq]
    exact smooth_bill_euler P D pr
  have splitP : (∏ p ∈ S, f p)*(∏ p ∈ T, f p) = ∏ p ∈ P, f p := by
    simpa only [S,T,not_le] using (Finset.prod_filter_mul_prod_filter_not P (fun p => p ≤ Y) f)
  have hsq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ∑ a ∈ Icc 1 D, 1/(a:ℝ)) supply 2
  rw [← splitP,mul_pow] at hsq
  have hs : (∏ p ∈ S, f p)^2 ≤ 4*((Y:ℝ)+1) :=
    small_euler_sq S Y (fun p h => ⟨pr p (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  have tp : ∀ p ∈ T, p.Prime := fun p h => pr p (mem_filter.mp h).1
  have tnon : 0 ≤ ∏ p ∈ T, f p := by
    apply prod_nonneg
    intro p h
    have hr : 1 < (p:ℝ) := by exact_mod_cast (tp p h).one_lt
    unfold f
    positivity
  have err : (∑ p ∈ T, 1/((p:ℝ)-1)) ≤ 2*∑ p ∈ T, 1/(p:ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p h
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (tp p h).two_le
    have pos : 0 < (p:ℝ)-1 := by linarith
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ pos (by linarith : 0 < (p:ℝ))]
    linarith
  have et := (euler_cap_exp T tp).trans (Real.exp_le_exp.mpr err)
  have ht := pow_le_pow_left₀ tnon et 2
  rw [show Real.exp (2*∑ p ∈ T, 1/(p:ℝ)) ^ 2 =
      Real.exp (4*∑ p ∈ T, 1/(p:ℝ)) by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring] at ht
  change _ ≤ 4*((Y:ℝ)+1)*Real.exp (4*∑ p ∈ T, 1/(p:ℝ))
  exact hsq.trans (mul_le_mul hs ht (sq_nonneg _) (by positivity))

/-- The prime band supplies a uniform same-endpoint lower bound on the
combined full and distant mass, with finite height parameters. -/
theorem moving_pincer {n s D Y K : ℕ} {A : Finset ℕ}
    (G : Greedy true n A) (hs : s ≤ 1) (lo : 3 ≤ D) (hi : s+D < n)
    (hy : 5 ≤ Y) (height : n-s ≤ Y^K) :
    (∑ a ∈ Icc 1 D, 1/(a:ℝ))^2 ≤ 4*((Y:ℝ)+1) *
      Real.exp (400*(weight n A + SixReturns.mass s (SixReturns.distant n s D A) + 102)
        + 4*(K:ℝ)/(Y:ℝ)) := by
  let P := ((Icc 2 D).filter Nat.Prime).filter (fun p => Y < p)
  have pr : ∀ p ∈ P, p.Prime ∧ Y ≤ p ∧ 5 ≤ p ∧ p ≤ D := by
    intro p h
    obtain ⟨u,v⟩ := mem_filter.mp h
    obtain ⟨w,t⟩ := mem_filter.mp u
    exact ⟨t,v.le,hy.trans v.le,(mem_Icc.mp w).2⟩
  have l := height_distant_mass (P := P) G hs lo hi (by omega) pr height
  have b : 4*∑ p ∈ P, 1/(p:ℝ) ≤
      400*(weight n A + SixReturns.mass s (SixReturns.distant n s D A) + 102)
        + 4*(K:ℝ)/(Y:ℝ) := by
    have key : 4*∑ p ∈ P, 1/(p:ℝ) =
        400*((∑ p ∈ P, 1/(p:ℝ)) - (K:ℝ)/(Y:ℝ))/100 + 4*(K:ℝ)/(Y:ℝ) := by ring
    rw [key]
    linarith [l]
  exact (harmonic_band D Y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr b) (by positivity))

end Erdos460.ExceptionPincer
#print axioms Erdos460.ExceptionPincer.oddEuler_sq
#print axioms Erdos460.ExceptionPincer.small_euler_sq

#print axioms Erdos460.ExceptionPincer.harmonic_band
#print axioms Erdos460.ExceptionPincer.moving_pincer
