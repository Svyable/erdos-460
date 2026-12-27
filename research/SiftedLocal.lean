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
theorem multiples_from {c : ℝ} {y X n t p : ℕ} {δ : ℝ}
    (sparse : Sparse y (2^X) δ) (hd : 0 < δ)
    (hp : 0 < p) (pt : p ∣ t) (tn : t ≤ n) (J : ℕ)
    (S : Finset ℕ)
    (start : weight n (S.filter fun m => t/p - m/p ≤ 2^X) ≤ c/p)
    (ok : ∀ m ∈ S, m < t ∧ p ∣ m ∧ Rough m y ∧ (n-m)/p ≤ 2^J) :
    weight n S ≤ (c + δ * ((J:ℝ)+1)) / p := by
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
  have bound (j : ℕ) : weight n (F (X+j)) ≤ (c+δ*j)/p := by
    induction j with
    | zero => simpa [F,f] using start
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
        have lt : 2^X ≤ L := Nat.pow_le_pow_right (by decide) (by omega : X ≤ X+j)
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

theorem multiples {y X n t p : ℕ} {δ : ℝ}
    (sparse : Sparse y X δ) (hd : 0 < δ) (_xp : 0 < X)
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
  have wide : Sparse y (2^X) δ := by
    intro a x hx
    exact sparse a x (by have : X < 2^X := Nat.lt_two_pow_self; omega)
  exact multiples_from wide hd hp pt tn J S base ok

/-- Across a single parent, sparse short labels and the product bound
for long labels jointly force vanishing prime reciprocal mass. -/
theorem label_small (ε : ℝ) (he : 0 < ε) :
    ∃ Y : ℕ, ∀ H : ℕ, 0 < H → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Y < p ∧ H ≤ Nat.log 2 p * p) →
      (∑ p ∈ P, Nat.log 2 p) ≤ H → (∑ p ∈ P, 1/(p:ℝ)) < ε := by
  classical
  obtain ⟨R,hR⟩ := exists_nat_gt (2/ε)
  have rp : (0:ℝ) < R := lt_trans (by positivity) hR
  have rn : 0 < R := by exact_mod_cast rp
  obtain ⟨y,X,_,sparse⟩ := sparse_exists (ε/2/R) (by positivity)
  refine ⟨X+y,?_⟩
  intro H h P ok bits
  rcases P.eq_empty_or_nonempty with e|ne
  · simpa [e] using he
  let a := P.min' ne
  have mem : a ∈ P := min'_mem _ _
  have ap := (ok a mem).1.pos
  let T := P.filter fun p => p ≤ R*a
  have count : (T.card:ℝ) ≤ ε/2/R * ((R*a:ℕ):ℝ) := by
    have := (ok a mem).2.1
    have al := Nat.le_mul_of_pos_left a rn
    apply sparse 1 (R*a) (by omega)
    intro p b
    obtain ⟨u,v⟩ := mem_filter.mp b
    obtain ⟨pr,l,_⟩ := ok p u
    refine ⟨by omega,by omega,Or.inr ?_⟩
    intro q pq d
    have := (pr.dvd_iff_eq pq.ne_one).mp d
    omega
  have near : (∑ p ∈ T, 1/(p:ℝ)) ≤ ε/2 := by
    calc
      _ ≤ ∑ _p ∈ T, 1/(a:ℝ) := by
        apply sum_le_sum
        intro p b
        have v : a ≤ p := min'_le _ _ (mem_filter.mp b).1
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast v)
      _ ≤ ε/2/R * ((R*a:ℕ):ℝ) * (1/(a:ℝ)) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right count (by positivity)
      _ = _ := by rw [Nat.cast_mul]; field_simp
  have far : (∑ p ∈ P \ T, 1/(p:ℝ)) ≤ 1/(R:ℝ) := by
    have sub : (∑ p ∈ P \ T, Nat.log 2 p) ≤ H :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)).trans bits
    calc
      _ ≤ ∑ p ∈ P \ T, (Nat.log 2 p:ℝ) / ((R:ℝ)*H) := by
        apply sum_le_sum
        intro p b
        obtain ⟨u,v⟩ := mem_sdiff.mp b
        have lt : R*a < p := lt_of_not_ge fun e => v (mem_filter.mpr ⟨u,e⟩)
        have pa : a ≤ p := (Nat.le_mul_of_pos_left a rn).trans lt.le
        have pp := (ok p u).1.pos
        have step : R*H ≤ Nat.log 2 p * p := by
          calc
            _ ≤ R*(Nat.log 2 a*a) := Nat.mul_le_mul_left R (ok a mem).2.2
            _ = Nat.log 2 a * (R*a) := by ring
            _ ≤ _ := Nat.mul_le_mul (Nat.log_mono_right pa) lt.le
        rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        exact_mod_cast step
      _ ≤ (H:ℝ) / ((R:ℝ)*H) := by
        rw [← sum_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast sub
      _ = _ := by field_simp
  have eq := sum_sdiff (f := fun p : ℕ => 1/(p:ℝ)) (show T ⊆ P from filter_subset _ _)
  have sm : 1/(R:ℝ) < ε/2 := by
    rw [div_lt_iff₀ rp]
    have := (div_lt_iff₀ he).mp hR
    linarith
  linarith only [eq,near,far,sm]

/-- Uniform in the parent, its age, the endpoint and the multiplier range. -/
theorem sifted_row (ε : ℝ) (he : 0 < ε) :
    ∃ Y : ℕ, ∀ n t H : ℕ, 0 < t → t ≤ n → t ≤ 2^H → 0 < H →
    ∀ (S : Finset ℕ) (P : ℕ → ℕ),
    (∀ m ∈ S, m < t ∧ (P m).Prime ∧ P m ∣ m ∧ P m ∣ t ∧
      ∃ J : ℕ, (n-m)/P m ≤ 2^J ∧
        2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 (P m) * P m) →
    (∀ m ∈ S, Rough m Y) → weight n S < ε := by
  classical
  obtain ⟨y,X,xp,sparse⟩ := sparse_exists (ε/2) (by positivity)
  let C : ℝ := (2^X:ℕ)
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨L,labels⟩ := label_small (ε/2/C) (by positivity)
  refine ⟨L+y,?_⟩
  intro n t H ht tn height h S P ok rough
  have pr : ∀ p ∈ S.image P, p.Prime ∧ p ∣ t := by
    intro p a
    obtain ⟨m,b,rfl⟩ := mem_image.mp a
    exact ⟨(ok m b).2.1,(ok m b).2.2.2.1⟩
  have bits : ∑ p ∈ S.image P, Nat.log 2 p ≤ H := by
    have dvd : (∏ p ∈ S.image P, p) ∣ t :=
      prod_primes_dvd _ (fun p a => (pr p a).1.prime) (fun p a => (pr p a).2)
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← prod_pow_eq_pow_sum]
    calc
      _ ≤ ∏ p ∈ S.image P, p := prod_le_prod (fun p a => Nat.pow_log_le_self 2 (pr p a).1.ne_zero)
      _ ≤ t := Nat.le_of_dvd ht dvd
      _ ≤ 2^H := height
  have cheap : (∑ p ∈ S.image P, 1/(p:ℝ)) < ε/2/C := by
    apply labels H h _ _ bits
    intro p a
    obtain ⟨m,b,rfl⟩ := mem_image.mp a
    obtain ⟨_,pp,d,_,J,_,cost⟩ := ok m b
    have z : L+y < P m := by
      rcases rough m b with e|e
      · exact False.elim (pp.not_dvd_one (e ▸ d))
      · exact e _ pp d
    refine ⟨pp,by omega,le_trans ?_ cost⟩
    have pos : 0 < 2 * max 1 (n-t) := by positivity
    exact (Nat.le_mul_of_pos_left H pos).trans (Nat.le_mul_of_pos_right _ (by omega))
  have maps : ∀ m ∈ S, P m ∈ S.image P := fun _ a => mem_image_of_mem P a
  unfold weight
  rw [← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ p ∈ S.image P, (C * (1/(p:ℝ)) + (ε/2) * (Nat.log 2 p:ℝ) / H) := by
      apply sum_le_sum
      intro p a
      have hp := (pr p a).1.pos
      let F := S.filter fun m => P m = p
      have ne : F.Nonempty := by
        obtain ⟨m,b,e⟩ := mem_image.mp a
        exact ⟨m,mem_filter.mpr ⟨b,e⟩⟩
      obtain ⟨x,hx,big⟩ := exists_max_image F (fun m => (n-m)/p) ne
      obtain ⟨sx,ex⟩ := mem_filter.mp hx
      obtain ⟨J,j,cost⟩ := (ok x sx).2.2.2.2
      rw [ex] at j cost
      have bound : weight n F ≤ (C + ε/2*((J:ℝ)+1))/p := by
        apply multiples sparse (by positivity) xp hp (pr p a).2 tn
        intro m b
        obtain ⟨s,e⟩ := mem_filter.mp b
        obtain ⟨lt,_,d,_,_⟩ := ok m s
        rw [e] at d
        refine ⟨lt,d,?_,(big m b).trans j⟩
        exact (rough m s).imp_right fun w q pq dq => lt_of_le_of_lt (by omega) (w q pq dq)
      apply bound.trans
      rw [add_div,mul_one_div]
      apply add_le_add le_rfl
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have z : H * (J+1) ≤ Nat.log 2 p * p :=
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left H
          (by positivity : 0 < 2 * max 1 (n-t)))).trans cost
      have zz : (H:ℝ) * (J+1) ≤ (Nat.log 2 p:ℝ) * p := by exact_mod_cast z
      linarith only [mul_le_mul_of_nonneg_left zz (by positivity : 0 ≤ ε/2)]
    _ < ε := by
      rw [sum_add_distrib,← mul_sum,← sum_div,← mul_sum]
      have z : (∑ p ∈ S.image P, (Nat.log 2 p:ℝ)) ≤ H := by exact_mod_cast bits
      have v := (lt_div_iff₀ cp).mp cheap
      have w : (ε/2) * (∑ p ∈ S.image P, (Nat.log 2 p:ℝ)) / H ≤ ε/2 := by
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left z (by positivity)
      linarith only [v,w]

/-- Only the children directly linked to a root or to the endpoint need
to pass the sieve. All later levels are unrestricted. -/
theorem sifted_forest (B : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ Y : ℕ, ∀ n H : ℕ, 0 < n → 0 < H → n ≤ 2^H →
      ∀ U R : Finset ℕ, U ⊆ Ico 1 n → R.card ≤ B →
      (∀ m ∈ U \ R, LocalLink n H U m) →
      (∀ m ∈ U \ R, LocalLink n H R m → Rough m Y) →
      weight n (U \ R) < ε := by
  classical
  let δ := ε / (4*((B:ℝ)+1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,row⟩ := sifted_row δ hd
  refine ⟨Y,?_⟩
  intro n H hn h height U R valid count ok sieve
  let S := U \ R
  let A := insert n (U ∩ R)
  have ex : ∀ m ∈ S, ∃ t p : ℕ, t ∈ insert n U ∧ m < t ∧
      p.Prime ∧ p ∣ m ∧ p ∣ t ∧ ∃ J : ℕ, (n-m)/p ≤ 2^J ∧
        2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 p * p := by
    intro m a
    obtain ⟨t,b,l,p,J,c,d,e,f,g⟩ := ok m a
    exact ⟨t,p,b,l,c,d,e,J,f,g⟩
  choose! T P spec using ex
  let F := fun t => S.filter fun m => T m = t
  have maps : ∀ m ∈ S, T m ∈ A ∪ S := by
    intro m a
    rcases mem_insert.mp (spec m a).1 with e|u
    · exact mem_union.mpr (Or.inl (mem_insert.mpr (Or.inl e)))
    by_cases v : T m ∈ R
    · exact mem_union.mpr (Or.inl (mem_insert.mpr (Or.inr (mem_inter.mpr ⟨u,v⟩))))
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨u,v⟩))
  have dis : Disjoint A S := by
    rw [disjoint_left]
    intro m a b
    obtain ⟨u,v⟩ := mem_sdiff.mp b
    rcases mem_insert.mp a with e|w
    · have := (mem_Ico.mp (valid u)).2
      omega
    · exact v (mem_inter.mp w).2
  have eq : weight n S = (∑ t ∈ A, weight n (F t)) + ∑ t ∈ S, weight n (F t) := by
    rw [← sum_union dis]
    exact (sum_fiberwise_of_maps_to maps (fun m => 1 / ((n-m:ℕ):ℝ))).symm
  have first : (∑ t ∈ A, weight n (F t)) ≤ ε/4 := by
    calc
      _ ≤ ∑ _t ∈ A, δ := by
        apply sum_le_sum
        intro t a
        have sz : 0 < t ∧ t ≤ n ∧ t ∈ insert n R := by
          rcases mem_insert.mp a with e|w
          · subst t
            exact ⟨hn,le_rfl,mem_insert_self _ _⟩
          obtain ⟨u,v⟩ := mem_inter.mp w
          have := mem_Ico.mp (valid u)
          exact ⟨by omega,by omega,mem_insert_of_mem v⟩
        apply le_of_lt
        apply row n t H sz.1 sz.2.1 (sz.2.1.trans height) h (F t) P
        · intro m b
          obtain ⟨u,e⟩ := mem_filter.mp b
          rw [← e]
          exact (spec m u).2
        · intro m b
          obtain ⟨u,e⟩ := mem_filter.mp b
          apply sieve m u
          obtain ⟨_,l,p,d,g,J,v,w⟩ := spec m u
          exact ⟨T m,by rw [e]; exact sz.2.2,l,P m,J,p,d,g,v,w⟩
      _ ≤ ((B:ℝ)+1)*δ := by
        rw [sum_const,nsmul_eq_mul]
        have ca : A.card ≤ B+1 :=
          (card_insert_le _ _).trans (Nat.add_le_add_right
            ((card_le_card inter_subset_right).trans count) _)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ca) hd.le
      _ = ε/4 := by unfold δ; field_simp
  have later : 2 * (∑ t ∈ S, weight n (F t)) ≤ weight n S := by
    rw [mul_sum]
    apply sum_le_sum
    intro t a
    have sz := mem_Ico.mp (valid (mem_sdiff.mp a).1)
    have cost := local_row (H := H) (t := t) (n := n) (by omega) sz.2.le
      (sz.2.le.trans height) h (F t) P (by
        intro m b
        obtain ⟨u,e⟩ := mem_filter.mp b
        rw [← e]
        exact (spec m u).2)
    rwa [max_eq_right (by omega : 1 ≤ n-t)] at cost
  change weight n S < ε
  linarith only [first,later,eq,he]

/-- A dyadic preliminary sieve at X^(1/D) implies this condition since
X ≤ d < 2X. The binary height forces all linked ages past any fixed cutoff. -/
theorem preliminary_vanishing (B D : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ H : ℕ, n ≤ 2^H →
      ∀ U R : Finset ℕ, U ⊆ Ico 1 n → R.card ≤ B →
      (∀ m ∈ U \ R, LocalLink n H U m) →
      (∀ m ∈ U \ R, LocalLink n H R m →
        ∀ q : ℕ, q.Prime → q ∣ m → n-m < 2*q^D) →
      weight n (U \ R) < ε := by
  obtain ⟨Y,bound⟩ := sifted_forest B ε he
  let Z := 2*Y^D
  refine ⟨2^(Z*Z)+1,?_⟩
  intro n hn H height U R valid card edges pre
  have large : Z*Z < H :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_lt_of_le (show 2^(Z*Z) < n by omega) height)
  apply bound n H (lt_of_lt_of_le (Nat.succ_pos _) hn) (by omega) height U R valid card edges
  intro m a r
  obtain ⟨t,w,l,p,J,pr,d,e,_,cost⟩ := edges m a
  have tn : t ≤ n := by
    rcases mem_insert.mp w with eq|u
    · omega
    · exact (mem_Ico.mp (valid u)).2.le
  have pl := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub e d)
  have low : H ≤ Nat.log 2 p * p := by
    apply le_trans _ cost
    have pos : 0 < 2 * max 1 (n-t) := by positivity
    exact (Nat.le_mul_of_pos_left H pos).trans (Nat.le_mul_of_pos_right _ (by omega))
  right
  intro q pq dq
  by_contra! le
  have small := (pre m a r q pq dq).trans_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left le D))
  have pz : p ≤ Z := by unfold Z; omega
  exact (not_lt_of_ge (low.trans (Nat.mul_le_mul ((Nat.log_le_self _ _).trans pz) pz))) large

end Erdos460.IntermediateLoss
#print axioms Erdos460.IntermediateLoss.sparse_exists
#print axioms Erdos460.IntermediateLoss.multiples
#print axioms Erdos460.IntermediateLoss.label_small
#print axioms Erdos460.IntermediateLoss.sifted_row
#print axioms Erdos460.IntermediateLoss.sifted_forest
#print axioms Erdos460.IntermediateLoss.preliminary_vanishing

#print axioms Erdos460.IntermediateLoss.multiples_from
