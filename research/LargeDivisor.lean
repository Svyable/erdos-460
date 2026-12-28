import research.CriticalStrip

open Finset
namespace Erdos460.IntermediateLoss

/-- A uniform short interval estimate at the power sieve cutoff.
The start can depend on all the previous choices. -/
def WindowRate (D : ℕ) (C : ℝ) : Prop :=
  ∀ z a : ℕ, ∀ T : Finset ℕ,
    (∀ v ∈ T, a ≤ v ∧ v < a+2^(z+1) ∧
      ∀ q : ℕ, q.Prime → q ∣ v → 2^z < 4*q^D) →
    (T.card:ℝ) ≤ C * 2^z / ((z:ℝ)+1)

open ErdosAverageCertificates in
private theorem raw_window :
    ∃ u r : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, r ≤ s → 0 < s →
      Sparse (2^s) (2^(s*u)) (c / s) := by
  obtain ⟨u,r,est⟩ := translatedRoughAsymptotic 1 (by norm_num)
  let c := Real.exp (-Real.eulerMascheroniConstant) + 1
  have cp : 0 < c := by unfold c; positivity
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨u,r,c / Real.log 2,by positivity,?_⟩
  intro s rs _sp a x hx T rule
  have ys : r ≤ 2^s := rs.trans Nat.lt_two_pow_self.le
  rw [pow_mul] at hx
  have cap : (T.card:ℝ) ≤ c*x/Real.log ((2^s:ℕ):ℝ) := by
    apply le_trans _ (est a x (2^s) ys hx).2
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun m : ℕ => (m:ℤ))
    · intro m hm
      obtain ⟨l,h,w⟩ := rule m hm
      exact mem_directLongSiftedInterval.mpr ⟨l,h,isRough_iff_avoidsZeroForbidden.mp w⟩
    · intro i _ j _ e
      exact Int.ofNat_inj.mp e
  apply cap.trans
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  exact le_of_eq (by ring)

-- End sieve
theorem window_rate (D : ℕ) : ∃ C : ℝ, 0 < C ∧ WindowRate D C := by
  obtain ⟨u,r,c,cp,h⟩ := raw_window
  let V := u+D+2
  have vp : 0 < V := by unfold V; omega
  let M := (r+1)*V
  let C : ℝ := max (2*(M:ℝ)) (4*c*V)
  have cm : 2*(M:ℝ) ≤ C := le_max_left _ _
  have cv : 4*c*V ≤ C := le_max_right _ _
  refine ⟨C,lt_of_lt_of_le (by positivity) cv,?_⟩
  intro z a T ok
  by_cases small : z < M
  · have count : T.card ≤ 2^(z+1) := by
      rw [← card_range (2^(z+1))]
      apply card_le_card_of_injOn (fun v => v-a)
      · intro v b
        have := ok v b
        exact mem_range.mpr (show v-a < 2^(z+1) by omega)
      · intro i b j d e
        have := (ok i b).1
        have := (ok j d).1
        change i-a = j-a at e
        omega
    have w : (T.card:ℝ) ≤ 2^z * 2 := by rw [← pow_succ]; exact_mod_cast count
    have zm : (z:ℝ)+1 ≤ M := by exact_mod_cast small
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul w zm (by positivity) (by positivity)).trans
      (by linarith only [mul_le_mul_of_nonneg_right cm (by positivity : (0:ℝ) ≤ 2^z)])
  let s := z/V
  have sr : r+1 ≤ s := (Nat.le_div_iff_mul_le vp).mpr (le_of_not_gt small)
  have sp : 0 < s := by omega
  have lower : s*V ≤ z := Nat.div_mul_le_self _ _
  have upper : z < (s+1)*V := (Nat.div_lt_iff_lt_mul vp).mp (Nat.lt_succ_self s)
  have gap : s*D + 2 ≤ z := by unfold V at lower; nlinarith
  have size : s*u ≤ z+1 := by unfold V at lower; nlinarith
  have cap := h s (by omega) sp a (2^(z+1)) (Nat.pow_le_pow_right (by decide) size) T (by
    intro v b
    obtain ⟨lo,hi,w⟩ := ok v b
    refine ⟨by omega,by omega,Or.inr ?_⟩
    intro q pr d
    by_contra! le
    have p : 4*q^D ≤ 2^z := by
      apply le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left le D))
      rw [← pow_mul,mul_comm]
      apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) gap)
      rw [pow_add]; exact le_rfl
    exact (not_le_of_gt (w q pr d)) p)
  apply cap.trans
  have scale : z+1 ≤ 2*s*V := by nlinarith [Nat.le_mul_of_pos_left V sp]
  have sc : (z:ℝ)+1 ≤ 2*s*V := by exact_mod_cast scale
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ,div_mul_eq_mul_div,div_le_div_iff₀
    (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right sc (by positivity : (0:ℝ) ≤ c*2^z),
    mul_le_mul_of_nonneg_right cv (by positivity : (0:ℝ) ≤ 2^z*s)]

/-- Only the quotient and the power sieve are used. Neither primality
of p nor an upper bound on the number of parents is required. -/
def FactorCell (n D k m p r : ℕ) : Prop :=
  0 < p ∧ 0 < r ∧ m = r*p ∧ (r+k)*p ≤ n ∧ n < (r+k+1)*p ∧
  n ≤ p*p ∧ p ≤ n-m ∧ ∀ q : ℕ, q.Prime → q ∣ m → n-m < 2*q^D

private theorem scale_cell {n D k m p r x : ℕ} (cell : FactorCell n D k m p r)
    (ex : Nat.log 2 (r+k) = x) :
    x+x ≤ Nat.log 2 n ∧ 2^(x+(Nat.log 2 n-(x+x))) < 2*p := by
  obtain ⟨pp,rp,_,lo,hi,sq,_⟩ := cell
  have low : 2^x ≤ r+k := ex ▸ Nat.pow_log_le_self 2 (by omega : r+k ≠ 0)
  have high : r+k+1 ≤ 2^(x+1) := by
    rw [← ex]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have le : r+k ≤ p := le_of_mul_le_mul_right (lo.trans sq) pp
  have xx : x+x ≤ Nat.log 2 n := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    rw [pow_add]
    exact (Nat.mul_le_mul low (low.trans le)).trans lo
  have np : 0 < n := lt_of_lt_of_le (by positivity) lo
  refine ⟨xx,?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℕ)^x by positivity)
  rw [← pow_add,← add_assoc,Nat.add_sub_of_le xx]
  apply (Nat.pow_log_le_self 2 np.ne').trans_lt
  apply hi.trans_le
  simpa only [pow_succ,mul_assoc] using Nat.mul_le_mul_right p high

private theorem narrow_cell {n D k m p r v w x y : ℕ}
    (a : FactorCell n D k m p r) (b : FactorCell n D k v w r)
    (low : 2^x ≤ r+k) (eq : x+x+y = Nat.log 2 n) :
    p < w + 2^(y+1) := by
  obtain ⟨_,rp,_,lo,_⟩ := a
  obtain ⟨_,_,_,first,hi,_⟩ := b
  by_contra! h
  have step := (Nat.mul_le_mul_left (r+k) h).trans lo
  rw [mul_add] at step
  rw [add_mul,one_mul] at hi
  have l : (r+k)*2^(y+1) ≤ w := by omega
  have large := (Nat.mul_le_mul_left (r+k) l).trans first
  have bad : 2^(Nat.log 2 n+1) ≤ n := by
    rw [← eq,add_assoc (x+x),pow_add,pow_add]
    rw [← mul_assoc] at large
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul low low)).trans large
  exact (not_le_of_gt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)) bad

/-- At fixed quotient scale, sieve both the cofactors and the short
interval of divisors. The sieve savings multiply. -/
theorem cell_band {n D k x : ℕ} {C : ℝ} (cp : 0 < C) (rate : WindowRate D C)
    (S : Finset ℕ) (P R : ℕ → ℕ)
    (ok : ∀ m ∈ S, FactorCell n D k m (P m) (R m) ∧ Nat.log 2 (R m+k) = x) :
    let y := Nat.log 2 n - (x+x)
    weight n S ≤ 2*C*C / (((x:ℝ)+1)*((y:ℝ)+1)) := by
  intro y
  have scale : ∀ m ∈ S, x+x+y = Nat.log 2 n ∧ 2^(x+y) < 2*P m := by
    intro m a
    obtain ⟨lo,hi⟩ := scale_cell (ok m a).1 (ok m a).2
    exact ⟨Nat.add_sub_of_le lo,hi⟩
  have rough : ∀ m ∈ S, ∀ q : ℕ, q.Prime → q ∣ m → 2^(x+y) < 4*q^D := by
    intro m a q pr d
    obtain ⟨_,_,_,_,_,_,le,pre⟩ := (ok m a).1
    have := pre q pr d
    have := (scale m a).2
    omega
  have count : ((S.image R).card:ℝ) ≤ C * 2^x / ((x:ℝ)+1) := by
    apply rate x 0
    intro r a
    obtain ⟨m,b,rfl⟩ := mem_image.mp a
    have hi : R m+k < 2^(x+1) := by
      rw [← (ok m b).2]
      exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    refine ⟨by omega,by omega,?_⟩
    intro q pr d
    have dm : q ∣ m := by rw [(ok m b).1.2.2.1]; exact dvd_mul_of_dvd_left d _
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right x y))
      (rough m b q pr dm)
  have maps : ∀ m ∈ S, R m ∈ S.image R := fun _ a => mem_image_of_mem R a
  unfold weight
  rw [← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ _r ∈ S.image R, (C*2^y / ((y:ℝ)+1)) * (2 / (2:ℝ)^(x+y)) := by
      apply sum_le_sum
      intro r a
      let T := S.filter fun m => R m = r
      obtain ⟨v,b,e⟩ := mem_image.mp a
      have ne : T.Nonempty := ⟨v,mem_filter.mpr ⟨b,e⟩⟩
      obtain ⟨w,hw,least⟩ := exists_min_image T P ne
      have cell : ∀ m ∈ T, FactorCell n D k m (P m) r := by
        intro m u
        obtain ⟨t,f⟩ := mem_filter.mp u
        rw [← f]
        exact (ok m t).1
      have inj : Set.InjOn P (T : Set ℕ) := by
        intro i u j v h
        have e1 := (cell i u).2.2.1
        have e2 := (cell j v).2.2.1
        rw [h] at e1
        exact e1.trans e2.symm
      have cap : (T.card:ℝ) ≤ C*2^y / ((y:ℝ)+1) := by
        rw [← card_image_of_injOn inj]
        apply rate y (P w)
        intro p u
        obtain ⟨m,t,rfl⟩ := mem_image.mp u
        obtain ⟨s,f⟩ := mem_filter.mp t
        have low : 2^x ≤ r+k := by
          rw [← f,← (ok m s).2]
          exact Nat.pow_log_le_self _ (by have := (ok m s).1.2.1; omega)
        refine ⟨least m t,narrow_cell (cell m t) (cell w hw) low (scale m s).1,?_⟩
        intro q pr d
        have dm : q ∣ m := by rw [(cell m t).2.2.1]; exact dvd_mul_of_dvd_right d _
        exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left y x))
          (rough m s q pr dm)
      calc
        _ ≤ ∑ _m ∈ T, 2 / (2:ℝ)^(x+y) := by
          apply sum_le_sum
          intro m u
          have s := (mem_filter.mp u).1
          obtain ⟨pp,_,_,_,_,_,le,_⟩ := (ok m s).1
          have pos : 0 < ((n-m:ℕ):ℝ) := by exact_mod_cast pp.trans_le le
          rw [div_le_div_iff₀ pos (by positivity),one_mul]
          exact_mod_cast (scale m s).2.le.trans (Nat.mul_le_mul_left 2 le)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right cap (by positivity)
    _ ≤ C*2^x / ((x:ℝ)+1) * ((C*2^y / ((y:ℝ)+1)) * (2 / (2:ℝ)^(x+y))) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right count (by positivity)
    _ = _ := by rw [pow_add]; field_simp

private theorem harmonic_cut (H L : ℕ) (hl : 0 < L) :
    (∑ x ∈ range (H+1), 1 / ((x:ℝ)+1)) ≤ L + ((H:ℝ)+1)/L := by
  calc
    _ ≤ ∑ x ∈ range (H+1), ((if x < L then (1:ℝ) else 0) + 1/(L:ℝ)) := by
      apply sum_le_sum
      intro x _
      split
      · exact le_add_of_le_of_nonneg (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
          (by simp) |>.trans (by norm_num)) (by positivity)
      · rw [zero_add]
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (show L ≤ x+1 by omega)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,
        nsmul_eq_mul,mul_one,mul_one_div,Nat.cast_add,Nat.cast_one]
      apply add_le_add_left
      apply Nat.cast_le.mpr
      exact (card_le_card (show ((range (H+1)).filter fun x => x < L) ⊆ range L from
        fun _ a => mem_range.mpr (mem_filter.mp a).2)).trans (card_range L).le

/-- The estimate is uniform in the multiplier k, which can vary with n.
The divisor p need not be prime. -/
theorem large_divisor_finite {D n k : ℕ} {C : ℝ} (cp : 0 < C) (rate : WindowRate D C)
    (L : ℕ) (hl : 0 < L) (S : Finset ℕ) (P R : ℕ → ℕ)
    (ok : ∀ m ∈ S, FactorCell n D k m (P m) (R m)) :
    let H := Nat.log 2 n
    ((H:ℝ)+3) * weight n S ≤ 6*C*C * (L + ((H:ℝ)+1)/L) := by
  intro H
  let f := fun m => Nat.log 2 (R m+k)
  let I := S.image f
  let g := fun x => H-(x+x)
  have small : ∀ x ∈ I, x+x ≤ H := by
    intro x a
    obtain ⟨m,b,rfl⟩ := mem_image.mp a
    exact (scale_cell (ok m b) rfl).1
  have sub : I ⊆ range (H+1) := by
    intro x a
    have := small x a
    exact mem_range.mpr (by omega)
  have inj : Set.InjOn g (I : Set ℕ) := by
    intro x a y b e
    have := small x a
    have := small y b
    unfold g at e
    omega
  have gsub : I.image g ⊆ range (H+1) := by
    intro x a
    obtain ⟨v,_,rfl⟩ := mem_image.mp a
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  let h := fun x : ℕ => 1 / ((x:ℝ)+1)
  have xsum : ∑ x ∈ I, h x ≤ L + ((H:ℝ)+1)/L :=
    (sum_le_sum_of_subset_of_nonneg sub (by intros; unfold h; positivity)).trans (harmonic_cut H L hl)
  have ysum : ∑ x ∈ I, h (g x) ≤ L + ((H:ℝ)+1)/L := by
    rw [← sum_image inj]
    exact (sum_le_sum_of_subset_of_nonneg gsub (by intros; unfold h; positivity)).trans
      (harmonic_cut H L hl)
  have maps : ∀ m ∈ S, f m ∈ I := fun _ a => mem_image_of_mem f a
  unfold weight
  rw [← sum_fiberwise_of_maps_to maps,mul_sum]
  calc
    _ ≤ ∑ x ∈ I, 2*C*C * (h x + 2*h (g x)) := by
      apply sum_le_sum
      intro x a
      have e : (H:ℝ) = (x:ℝ)+x+g x := by
        have := small x a
        exact_mod_cast (show H = x+x+g x by unfold g; omega)
      have cost := cell_band (n := n) (k := k) (x := x) cp rate
        (S.filter fun m => f m = x) P R (by
          intro m b
          exact ⟨ok m (mem_filter.mp b).1,(mem_filter.mp b).2⟩)
      apply le_trans (mul_le_mul_of_nonneg_left cost (by positivity : (0:ℝ) ≤ H+3))
      change ((H:ℝ)+3) * (2*C*C / (((x:ℝ)+1)*((g x:ℝ)+1))) ≤ _
      unfold h
      rw [e]
      apply le_of_eq
      field_simp
      ring
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum]
      have z := add_le_add xsum (mul_le_mul_of_nonneg_left ysum (by norm_num : (0:ℝ) ≤ 2))
      linarith only [mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ) ≤ 2*C*C)]

/-- Uniform pointwise vanishing of every fixed-multiplier family on
the large-divisor side of the hyperbola. -/
theorem large_divisor_vanishing (D : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, ∀ S : Finset ℕ,
      (∀ m ∈ S, ∃ p r : ℕ, FactorCell n D k m p r) → weight n S < ε := by
  obtain ⟨C,cp,rate⟩ := window_rate D
  obtain ⟨L,big⟩ := exists_nat_gt (12*C*C/ε)
  have lp : 0 < (L:ℝ) := lt_trans (by positivity) big
  have hl : 0 < L := by exact_mod_cast lp
  refine ⟨2^(L*L),?_⟩
  intro n hn k S ok
  choose! P R spec using ok
  have bound := large_divisor_finite cp rate L hl S P R spec
  let H := Nat.log 2 n
  have h : (L:ℝ)*L ≤ H := by
    exact_mod_cast (Nat.le_log_of_pow_le (by decide : 1 < 2) hn)
  have small : (L:ℝ) + ((H:ℝ)+1)/L ≤ 2*((H:ℝ)+3)/L := by
    rw [le_div_iff₀ lp,add_mul,div_mul_cancel₀ _ lp.ne']
    linarith
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ H+3)
  apply lt_of_le_of_lt bound
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left small (by positivity : (0:ℝ) ≤ 6*C*C))
  rw [← mul_div_assoc,div_lt_iff₀ lp]
  linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp big)
    (by positivity : (0:ℝ) < H+3)]

/-- Pay for the remaining narrow range just below the square root by
sieving the marks directly in each age band. -/
theorem medium_divisor {D n k L : ℕ} {C : ℝ} (cp : 0 < C) (rate : WindowRate D C)
    (lp : 0 < L) (S : Finset ℕ)
    (ok : ∀ m ∈ S, 2^(2*L*(k+2)) ≤ n-m ∧
      (∀ q : ℕ, q.Prime → q ∣ m → n-m < 2*q^D) ∧
      ∃ p : ℕ, p ≤ n-m ∧ n-m < (k+1)*p ∧ p*p < n ∧ n^L ≤ p^(2*L+1)) :
    weight n S ≤ C/L := by
  classical
  rcases S.eq_empty_or_nonempty with e|ne
  · simp only [e,weight,sum_empty]; positivity
  let f := fun m => Nat.log 2 (n-m)
  let I := S.image f
  let H := Nat.log 2 n
  have facts : ∀ z ∈ I, 2*L*(k+2) ≤ z ∧ z+z ≤ H+(k+k) ∧ H*L ≤ (z+1)*(2*L+1) := by
    intro z a
    obtain ⟨m,b,rfl⟩ := mem_image.mp a
    obtain ⟨old,_,p,le,hi,sq,close⟩ := ok m b
    have dp : 0 < n-m := lt_of_lt_of_le (by positivity) old
    have np : 0 < n := by omega
    have lo : 2^(f m) ≤ n-m := Nat.pow_log_le_self 2 dp.ne'
    have up : n-m < 2^(f m+1) := Nat.lt_pow_succ_log_self (by decide) _
    refine ⟨Nat.le_log_of_pow_le (by decide) old,?_,?_⟩
    · have h : n-m ≤ 2^k*p := hi.le.trans (Nat.mul_le_mul_right p Nat.lt_two_pow_self)
      have bound : 2^(f m + f m) ≤ 2^(k+k)*n := by
        rw [pow_add,pow_add]
        apply (Nat.mul_le_mul (lo.trans h) (lo.trans h)).trans
        rw [mul_mul_mul_comm]
        exact Nat.mul_le_mul_left _ sq.le
      have z := bound.trans_lt (Nat.mul_lt_mul_of_pos_left
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) (by positivity))
      rw [← pow_add] at z
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp z
      unfold H
      omega
    · have pow : 2^(H*L) ≤ 2^((f m+1)*(2*L+1)) := by
        rw [pow_mul,pow_mul]
        exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 np.ne') L).trans
          (close.trans (Nat.pow_le_pow_left (le.trans up.le) _))
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp pow
  obtain ⟨z,a,least⟩ := exists_min_image I id (ne.image f)
  obtain ⟨old,_,close⟩ := facts z a
  have count : I.card * L ≤ z+1 := by
    have c : I.card ≤ (z+1)/L := by
      rw [← card_range ((z+1)/L)]
      apply card_le_card_of_injOn (fun x => x-z)
      · intro x b
        have le : z ≤ x := least x b
        have up := (facts x b).2.1
        apply mem_range.mpr
        change x-z < (z+1)/L
        apply (Nat.le_div_iff_mul_le lp).mpr
        have q := Nat.mul_le_mul_right L up
        have eq := Nat.sub_add_cancel le
        nlinarith [congrArg (fun i : ℕ => i*L) eq]
      · intro x b y d e
        have l : z ≤ x := least x b
        have r : z ≤ y := least y d
        change x-z = y-z at e
        omega
    exact (Nat.le_div_iff_mul_le lp).mp c
  have maps : ∀ m ∈ S, f m ∈ I := fun _ b => mem_image_of_mem f b
  unfold weight
  rw [← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ _x ∈ I, C/((z:ℝ)+1) := by
      apply sum_le_sum
      intro x b
      let T := S.filter fun m => f m = x
      have band : ∀ m ∈ T, 2^x ≤ n-m ∧ n-m < 2^(x+1) := by
        intro m u
        obtain ⟨v,e⟩ := mem_filter.mp u
        have dp : 0 < n-m := lt_of_lt_of_le (by positivity) (ok m v).1
        rw [← e]
        exact ⟨Nat.pow_log_le_self 2 dp.ne', Nat.lt_pow_succ_log_self (by decide) _⟩
      have cap : (T.card:ℝ) ≤ C*2^x / ((x:ℝ)+1) := by
        apply rate x (n-2^(x+1))
        intro m u
        obtain ⟨lo,hi⟩ := band m u
        have pos : 0 < 2^x := by positivity
        refine ⟨by omega,by omega,?_⟩
        intro q pr d
        have := (ok m (mem_filter.mp u).1).2.1 q pr d
        omega
      calc
        _ ≤ ∑ _m ∈ T, 1 / (2:ℝ)^x := by
          apply sum_le_sum
          intro m u
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (band m u).1)
        _ ≤ C / ((x:ℝ)+1) := by
          rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity)]
          rwa [div_mul_eq_mul_div]
        _ ≤ _ := div_le_div_of_nonneg_left cp.le (by positivity)
          (by have h : (z:ℝ) ≤ x := by exact_mod_cast (show z ≤ x from least x b)
              linarith)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have l : (I.card:ℝ)*L ≤ z+1 := by exact_mod_cast count
      linarith only [mul_le_mul_of_nonneg_left l cp.le]

/-- For a prescribed error, remove a whole power range below sqrt n.
Only the divisor and the power sieve are needed. -/
theorem power_gap (D : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ S : Finset ℕ,
      (∀ m ∈ S, 0 < m ∧ N ≤ n-m ∧
        (∀ q : ℕ, q.Prime → q ∣ m → n-m < 2*q^D) ∧
        ∃ p : ℕ, 0 < p ∧ p ∣ m ∧ p ≤ n-m ∧ k*p ≤ n-m ∧ n-m < (k+1)*p ∧
          n^L ≤ p^(2*L+1)) → weight n S < ε := by
  classical
  obtain ⟨C,cp,rate⟩ := window_rate D
  obtain ⟨L,hL⟩ := exists_nat_gt (C/(ε/2))
  have lp : 0 < (L:ℝ) := lt_trans (by positivity) hL
  have hl : 0 < L := by exact_mod_cast lp
  obtain ⟨M,large⟩ := large_divisor_vanishing D (ε/2) (by positivity)
  refine ⟨L,hl,?_⟩
  intro k
  refine ⟨max M (2^(2*L*(k+2))),?_⟩
  intro n hn S ok
  let T := S.filter fun m => ∃ p r, FactorCell n D k m p r
  have upper := large n (le_trans (le_max_left _ _) hn) k T (fun _ a => (mem_filter.mp a).2)
  have lower : weight n (S \ T) ≤ C/L := by
    apply medium_divisor (k := k) cp rate hl
    intro m a
    obtain ⟨b,no⟩ := mem_sdiff.mp a
    obtain ⟨mp,age,s,p,pp,d,lo,kp,hi,pow⟩ := ok m b
    refine ⟨(le_max_right _ _).trans age,s,p,lo,hi,?_,pow⟩
    by_contra! sq
    apply no
    have eq := Nat.div_mul_cancel d
    have pos := Nat.div_pos (Nat.le_of_dvd mp d) pp
    refine mem_filter.mpr ⟨b,p,m/p,pp,pos,eq.symm,?_,?_,sq,lo,s⟩
    · rw [add_mul,eq]
      omega
    · rw [add_assoc,add_mul,eq]
      omega
  have split : weight n (S \ T) + weight n T = weight n S := sum_sdiff (filter_subset _ _)
  have small : C/L < ε/2 := (div_lt_iff₀ lp).mpr (by linarith only [(div_lt_iff₀ (by positivity : 0 < ε/2)).mp hL])
  linarith only [split,lower,upper,small]

/-- The same packet data, restricted to shared primes below a fixed
power of n strictly smaller than one half. -/
def BelowPacket (B η : ℝ) (D K k L A : ℕ) : Prop :=
  ∃ n ≥ A, ∃ H : ℕ, n ≤ 2^H ∧ ∃ V R : Finset ℕ,
    V ⊆ Ico 1 n ∧ R ⊆ Ico 1 n ∧ Disjoint V R ∧ weight n R ≤ B ∧ η ≤ weight n V ∧
    ∀ m ∈ V, (∀ q : ℕ, q.Prime → q ∣ m → n-m < 2*q^D) ∧
      ∃ t ∈ R, A < n-t ∧ ∃ p J : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ t ∧
        t = m + k*p ∧ (n-m)/p ≤ 2^J ∧ J < K ∧
        2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 p * p ∧
        Nat.log 2 p * p < 2 * max 1 (n-t) * H * (K+1) ∧ p^(2*L+1) < n^L

theorem reduce_packet {B η : ℝ} {D K k : ℕ} (hk : 0 < k) (he : 0 < η)
    (pack : ∀ A, Packet B η D K k A) :
    ∃ L : ℕ, 0 < L ∧ ∀ A, BelowPacket B (η/2) D K k L A := by
  classical
  obtain ⟨L,lp,cut⟩ := power_gap D (η/2) (by positivity)
  obtain ⟨N,small⟩ := cut k
  refine ⟨L,lp,?_⟩
  intro A
  obtain ⟨n,hn,H,height,V,R,v,r,dis,mass,rich,cert⟩ := pack (max N A)
  have ex : ∀ m ∈ V, ∃ t p J : ℕ, t ∈ R ∧ max N A < n-t ∧ p.Prime ∧ p ∣ m ∧ p ∣ t ∧
      t = m+k*p ∧ (n-m)/p ≤ 2^J ∧ J < K ∧
      2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 p * p ∧
      Nat.log 2 p * p < 2 * max 1 (n-t) * H * (K+1) := by
    intro m a
    obtain ⟨t,b,l,p,J,h⟩ := (cert m a).2
    exact ⟨t,p,J,b,l,h⟩
  choose! T P J spec using ex
  let W := V.filter fun m => P m ^ (2*L+1) < n^L
  have cheap : weight n (V \ W) < η/2 := by
    apply small n (by omega)
    intro m a
    obtain ⟨b,no⟩ := mem_sdiff.mp a
    obtain ⟨u,age,pr,d,g,e,_,_,cost,_⟩ := spec m b
    have va := mem_Ico.mp (v b)
    have ta := mem_Ico.mp (r u)
    have pl := Nat.le_of_dvd ta.1 g
    have ph : Nat.log 2 (P m) ≤ H :=
      (Nat.log_mono_right (pl.trans (ta.2.le.trans height))).trans (Nat.log_pow (by decide) H).le
    have hp : 0 < H := by
      by_contra! z
      rw [show H = 0 by omega,pow_zero] at height
      omega
    have twice : 2 * max 1 (n-T m) ≤ P m := by
      apply le_of_mul_le_mul_right _ hp
      apply le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos (J m)) |>.trans cost)
      rw [mul_comm (P m) H]
      exact Nat.mul_le_mul_right _ ph
    have base : P m ≤ k*P m := Nat.le_mul_of_pos_left _ hk
    refine ⟨va.1,by omega,(cert m b).1,P m,pr.pos,d,by omega,by omega,?_,?_⟩
    · rw [add_mul,one_mul]
      omega
    · exact le_of_not_gt fun l => no (mem_filter.mpr ⟨b,l⟩)
  have sub : W ⊆ V := filter_subset _ _
  have split : weight n (V \ W) + weight n W = weight n V := sum_sdiff sub
  refine ⟨n,by omega,H,height,W,R,sub.trans v,r,dis.mono_left sub,mass,
    by linarith only [split,cheap,rich],?_⟩
  intro m a
  obtain ⟨b,pow⟩ := mem_filter.mp a
  obtain ⟨u,age,pr,d,g,e,j,l,c,z⟩ := spec m b
  exact ⟨(cert m b).1,T m,u,by omega,P m,J m,pr,d,g,e,j,l,c,z,pow⟩

theorem two_power_gap {B η : ℝ} {D K : ℕ} (he : 0 < η)
    (pack : ∀ A, Packet B η D K 2 A) :
    ∃ L : ℕ, 0 < L ∧ ∀ A, BelowPacket B (η/2) D K 2 L A :=
  reduce_packet (by decide) he pack

theorem persists_iff_below (B : ℝ) (hb : 0 ≤ B) (D : ℕ) :
    Persists B D ↔ ∃ K k L : ℕ, 0 < k ∧ k ≤ 2^K ∧ 0 < L ∧
      ∃ η : ℝ, 0 < η ∧ ∀ A : ℕ, BelowPacket B η D K k L A := by
  rw [persists_iff_packet B hb D]
  constructor
  · rintro ⟨K,k,hk,b,η,he,pack⟩
    obtain ⟨L,l,v⟩ := reduce_packet hk he pack
    exact ⟨K,k,L,hk,b,l,η/2,by positivity,v⟩
  · rintro ⟨K,k,L,hk,b,_,η,he,v⟩
    refine ⟨K,k,hk,b,η,he,?_⟩
    intro A
    obtain ⟨n,hn,H,hh,V,R,a,c,d,e,f,g⟩ := v A
    refine ⟨n,hn,H,hh,V,R,a,c,d,e,f,?_⟩
    intro m u
    obtain ⟨s,t,r,l,p,J,pr,dm,dt,eq,j,w,lo,hi,_⟩ := g m u
    exact ⟨s,t,r,l,p,J,pr,dm,dt,eq,j,w,lo,hi⟩

/-- The exact k=2 obstruction starts beyond the linear power. -/
theorem no_two_linear (B η : ℝ) (he : 0 < η) (K A : ℕ) :
    ¬ Packet B η 1 K 2 A := by
  rintro ⟨n,_,H,_,V,R,_,r,_,_,heavy,cert⟩
  obtain ⟨m,b⟩ : V.Nonempty := by
    by_contra! e
    simp [weight,e] at heavy
    exact he.not_ge heavy
  obtain ⟨s,t,u,_,p,_,pr,d,_,eq,_⟩ := cert m b
  have := s p pr d
  rw [pow_one] at this
  have := (mem_Ico.mp (r u)).2
  omega

end Erdos460.IntermediateLoss
#print axioms Erdos460.IntermediateLoss.window_rate
#print axioms Erdos460.IntermediateLoss.cell_band
#print axioms Erdos460.IntermediateLoss.large_divisor_finite
#print axioms Erdos460.IntermediateLoss.large_divisor_vanishing
#print axioms Erdos460.IntermediateLoss.medium_divisor
#print axioms Erdos460.IntermediateLoss.power_gap
#print axioms Erdos460.IntermediateLoss.reduce_packet
#print axioms Erdos460.IntermediateLoss.two_power_gap
#print axioms Erdos460.IntermediateLoss.persists_iff_below
#print axioms Erdos460.IntermediateLoss.no_two_linear
