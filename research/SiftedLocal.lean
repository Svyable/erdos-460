import research.IntermediateLoss
import ErdosAverageCertificates.Analytic.RoughAsymptotic

open Finset
namespace Erdos460.IntermediateLoss

/-- Eligibility at a fixed small-prime cutoff. The cutoff below depends
only on the requested accuracy, never on the endpoint. -/
def Sparse (y X : ℕ) (δ : ℝ) : Prop :=
  ∀ (a : ℤ) (x : ℕ), X ≤ x → ∀ S : Finset ℕ,
    (∀ m ∈ S, a ≤ (m:ℤ) ∧ (m:ℤ) < a+x ∧ Rough m y) →
    (S.card:ℝ) ≤ δ*x

open ErdosAverageCertificates in
theorem sparse_exists (δ : ℝ) (hd : 0 < δ) :
    ∃ y X : ℕ, 0 < X ∧ Sparse y X δ := by
  classical
  let c := Real.exp (-Real.eulerMascheroniConstant) + 1
  obtain ⟨u,b,h⟩ := translatedRoughAsymptotic 1 (by norm_num)
  obtain ⟨r,hr⟩ := exists_nat_gt (Real.exp (c/δ))
  let y := r+b+2
  have yp : (1:ℝ) < y := by exact_mod_cast (show 1 < y by unfold y; omega)
  have lp := Real.log_pos yp
  have le : c/δ ≤ Real.log y := by
    rw [← Real.exp_le_exp,Real.exp_log (by linarith : (0:ℝ) < y)]
    exact hr.le.trans (Nat.cast_le.mpr (by unfold y; omega))
  refine ⟨y,y^u+1,by omega,?_⟩
  intro a x hx S rule
  have cap : (S.card:ℝ) ≤ c*x/Real.log y := by
    apply le_trans _ (h a x y (by unfold y; omega) (by omega)).2
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun m : ℕ => (m:ℤ))
    · intro m hm
      obtain ⟨s,t,w⟩ := rule m hm
      exact mem_directLongSiftedInterval.mpr ⟨s,t,isRough_iff_avoidsZeroForbidden.mp w⟩
    · intro i _ j _ e
      exact Int.ofNat_inj.mp e
  apply cap.trans
  rw [div_le_iff₀ lp]
  have v := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp le) (Nat.cast_nonneg (α := ℝ) x)
  linarith only [v]

/-- A quotient interval is an ordinary translated interval in m/p.
The local label p divides t and m, so no progression sieve is needed. -/
theorem multiples {y X n t p : ℕ} {δ : ℝ}
    (sparse : Sparse y X δ) (hd : 0 < δ) (xp : 0 < X)
    (hp : 0 < p) (pt : p ∣ t) (tn : t ≤ n) (J : ℕ)
    (S : Finset ℕ) (ok : ∀ m ∈ S, m < t ∧ p ∣ m ∧ Rough m y ∧ (n-m)/p ≤ 2^J) :
    weight n S ≤ ((2^X:ℕ) + δ * ((J:ℝ)+1)) / p := by
  classical
  let f := fun m : ℕ => t/p - m/p
  have info : ∀ m ∈ S, 0 < f m ∧ f m ≤ 2^J ∧ f m*p ≤ n-m ∧ Rough (m/p) y := by
    intro m a
    obtain ⟨lt,d,r,j⟩ := ok m a
    have e : f m*p = t-m := by
      unfold f
      rw [Nat.sub_mul,Nat.div_mul_cancel pt,Nat.div_mul_cancel d]
    have v : f m*p ≤ n-m := by omega
    refine ⟨Nat.pos_of_ne_zero (fun z => ?_), (Nat.le_div_iff_mul_le hp).mpr v |>.trans j,v,Or.inr ?_⟩
    · rw [z,zero_mul] at e
      omega
    · intro q pr dq
      have qm := dvd_trans dq (Nat.div_dvd_of_dvd d)
      rcases r with r|r
      · exact False.elim (pr.not_dvd_one (r ▸ qm))
      · exact r q pr qm
  let F := fun j => S.filter fun m => f m ≤ 2^j
  have inj : Set.InjOn (fun m => m/p) (S : Set ℕ) := by
    intro i a k b e
    change i/p=k/p at e
    have u := Nat.div_mul_cancel (ok i a).2.1
    have v := Nat.div_mul_cancel (ok k b).2.1
    rw [e] at u
    omega
  have fi : Set.InjOn f (S : Set ℕ) := by
    intro i a k b e
    apply inj a b
    have hi := (info i a).1
    have := (info k b).1
    change i/p = k/p
    unfold f at *
    omega
  have base : weight n (F X) ≤ ((2^X:ℕ):ℝ)/p := by
    have count : (F X).card ≤ 2^X := by
      apply le_trans _ (show (Ioc 0 (2^X:ℕ)).card ≤ 2^X by simp)
      apply card_le_card_of_injOn f
      · intro m a
        obtain ⟨u,v⟩ := mem_filter.mp a
        exact mem_Ioc.mpr ⟨(info m u).1,v⟩
      · intro i a k b e
        exact fi (mem_filter.mp a).1 (mem_filter.mp b).1 e
    calc
      _ ≤ ∑ _m ∈ F X, 1/(p:ℝ) := by
        apply sum_le_sum
        intro m a
        obtain ⟨u,_,v,_⟩ := info m (mem_filter.mp a).1
        have l : p ≤ n-m := (Nat.le_mul_of_pos_left _ u).trans v
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast l)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_one_div]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (by positivity)
  have bound (j : ℕ) : weight n (F (X+j)) ≤ (((2^X:ℕ):ℝ)+δ*j)/p := by
    induction j with
    | zero => simpa using base
    | succ j ih =>
      let L := 2^(X+j)
      let T := F (X+j.succ) \ F (X+j)
      have lp : 0 < L := by unfold L; positivity
      have step : 2^(X+j.succ) = 2*L := by
        rw [Nat.add_succ,pow_succ,mul_comm]
      have sub : F (X+j) ⊆ F (X+j.succ) := by
        intro m a
        obtain ⟨s,u⟩ := mem_filter.mp a
        exact mem_filter.mpr ⟨s,u.trans (by rw [step]; change L ≤ 2*L; omega)⟩
      have rule : ∀ m ∈ T, m ∈ S ∧ L < f m ∧ f m ≤ 2*L := by
        intro m a
        obtain ⟨b,c⟩ := mem_sdiff.mp a
        obtain ⟨s,u⟩ := mem_filter.mp b
        rw [step] at u
        exact ⟨s,lt_of_not_ge fun e => c (mem_filter.mpr ⟨s,e⟩),u⟩
      have count : (T.card:ℝ) ≤ δ*L := by
        have lt : X ≤ L := by
          have : X+j < L := Nat.lt_two_pow_self
          omega
        have eq := card_image_of_injOn (s := T) (f := fun m => m/p)
          (by intro i a k b e; exact inj (rule i a).1 (rule k b).1 e)
        rw [← eq]
        apply sparse ((t/p:ℕ) - 2*(L:ℤ)) L lt
        intro v a
        obtain ⟨m,b,rfl⟩ := mem_image.mp a
        obtain ⟨s,lo,hi⟩ := rule m b
        unfold f at lo hi
        exact ⟨by omega,by omega,(info m s).2.2.2⟩
      have extra : weight n T ≤ δ / p := by
        calc
          _ ≤ ∑ _m ∈ T, 1/((L:ℝ)*p) := by
            apply sum_le_sum
            intro m a
            obtain ⟨s,lo,_⟩ := rule m a
            have v := (Nat.mul_le_mul_right p lo.le).trans (info m s).2.2.1
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast v)
          _ ≤ δ*L*(1/((L:ℝ)*p)) := by
            rw [sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right count (by positivity)
          _ = _ := by field_simp
      have eq : weight n T + weight n (F (X+j)) = weight n (F (X+j.succ)) :=
        sum_sdiff sub
      rw [← eq,Nat.cast_succ]
      apply le_trans (add_le_add extra ih)
      apply le_of_eq
      ring
  have all : F (X+J) = S := by
    apply filter_eq_self.mpr
    intro m a
    exact (info m a).2.1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have endb := bound J
  rw [all] at endb
  exact endb.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

end Erdos460.IntermediateLoss
#print axioms Erdos460.IntermediateLoss.sparse_exists
#print axioms Erdos460.IntermediateLoss.multiples
