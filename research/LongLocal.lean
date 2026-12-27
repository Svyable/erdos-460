import research.SiftedLocal
import research.VanishingForest

open Finset
namespace Erdos460.IntermediateLoss

/-- An empty initial quotient interval removes the additive cost per label. -/
theorem long_row {y X : ℕ} {δ : ℝ} (sparse : Sparse y (2^X) δ) (hd : 0 < δ)
    {n t H : ℕ} (ht : 0 < t) (tn : t ≤ n) (height : t ≤ 2^H)
    (h : 0 < H) (S : Finset ℕ) (P : ℕ → ℕ)
    (long : ∀ m ∈ S, 2^X < t/P m - m/P m)
    (rough : ∀ m ∈ S, Rough m y)
    (ok : ∀ m ∈ S, m < t ∧ (P m).Prime ∧ P m ∣ m ∧ P m ∣ t ∧
      ∃ J : ℕ, (n-m)/P m ≤ 2^J ∧
        2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 (P m) * P m) :
    2 * weight n S ≤ δ / ((max 1 (n-t) : ℕ) : ℝ) := by
  let B := max 1 (n-t)
  have bp : 0 < B := by unfold B; omega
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
  have bound : 2 * (B:ℝ) * H * weight n S ≤ δ*H := by
    have maps : ∀ m ∈ S, P m ∈ S.image P := fun _ a => mem_image_of_mem P a
    unfold weight
    rw [← sum_fiberwise_of_maps_to maps, mul_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bits : ((∑ p ∈ S.image P, Nat.log 2 p : ℕ) : ℝ) ≤ H) hd.le)
    rw [Nat.cast_sum,mul_sum]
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
    have bill : weight n F ≤ (0 + δ*((J:ℝ)+1))/p := by
      apply multiples_from sparse hd hp (pr p a).2 tn J F
      · have empty : (F.filter fun m => t/p - m/p ≤ 2^X) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro m b
          obtain ⟨u,v⟩ := mem_filter.mp b
          obtain ⟨s,e⟩ := mem_filter.mp u
          rw [← e] at v
          exact (not_lt_of_ge v) (long m s)
        rw [empty]
        simp [weight]
      · intro m b
        obtain ⟨s,e⟩ := mem_filter.mp b
        obtain ⟨lt,_,d,_,_⟩ := ok m s
        rw [e] at d
        exact ⟨lt,d,rough m s,(big m b).trans j⟩
    apply le_trans (mul_le_mul_of_nonneg_left bill (by positivity : (0:ℝ) ≤ 2 * B * H))
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < p)]
    have vc : 2*(B:ℝ)*H*(J+1) ≤ (Nat.log 2 p:ℝ)*p := by
      unfold B
      exact_mod_cast cost
    linarith only [mul_le_mul_of_nonneg_left vc hd.le]
  change 2 * weight n S ≤ δ / (B:ℝ)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < B)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < H)
  linarith only [bound]

/- Sieve on the scale of the parent age. A fixed power gap pays
the logarithmic fee uniformly across all parent ages. -/
open ErdosAverageCertificates in
theorem late_row (D E : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ L ≥ M, ∀ n t H : ℕ,
    0 < t → t ≤ n → t ≤ 2^H → 0 < H → 2^L ≤ n-t →
    ∀ (S : Finset ℕ) (P : ℕ → ℕ),
    (∀ m ∈ S, n-t ≤ (t/P m - m/P m)^E) →
    (∀ m ∈ S, ∀ q : ℕ, q.Prime → q ∣ m → n-m < 2*q^D) →
    (∀ m ∈ S, m < t ∧ (P m).Prime ∧ P m ∣ m ∧ P m ∣ t ∧
      ∃ J : ℕ, (n-m)/P m ≤ 2^J ∧
        2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 (P m) * P m) →
    weight n S ≤ C * fee L (n-t) := by
  obtain ⟨u,r,sieve⟩ := translatedRoughAsymptotic 1 (by norm_num)
  let V := u*E+D+1
  have vp : 0 < V := by unfold V; omega
  let c := Real.exp (-Real.eulerMascheroniConstant) + 1
  have cp : 0 < c := by unfold c; positivity
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4*(V:ℝ)*c/Real.log 2,by positivity,(r+1)*V,?_⟩
  intro L lm n t H ht tn height h age S P long pre ok
  let w := Nat.log 2 (n-t)
  have low : L ≤ w := Nat.le_log_of_pow_le (by decide : 1 < 2) age
  have bp : 0 < n-t := lt_of_lt_of_le (by positivity) age
  have bw : 2^w ≤ n-t := Nat.pow_log_le_self 2 bp.ne'
  let j := w/V
  have jr : r+1 ≤ j := (Nat.le_div_iff_mul_le vp).mpr (lm.trans low)
  have jp : 0 < j := by omega
  have jw : j*V ≤ w := (Nat.le_div_iff_mul_le vp).mp le_rfl
  have upper : w < (j+1)*V := lt_of_not_ge fun e =>
    (Nat.not_succ_le_self j) ((Nat.le_div_iff_mul_le vp).mpr e)
  have scale : L+w ≤ 4*V*j := by
    have vj := Nat.le_mul_of_pos_left V jp
    nlinarith
  let y : ℕ := 2^j
  have yl : r ≤ y := by
    have : j < y := Nat.lt_two_pow_self
    omega
  let δ := c / ((j:ℝ)*Real.log 2)
  have hd : 0 < δ := by unfold δ; positivity
  have sparse : Sparse y (2^(j*u)) δ := by
    intro a x hx T rule
    rw [pow_mul] at hx
    have cap : (T.card:ℝ) ≤ c*x/Real.log y := by
      apply le_trans _ (sieve a x y yl hx).2
      apply Nat.cast_le.mpr
      apply card_le_card_of_injOn (fun m : ℕ => (m:ℤ))
      · intro m hm
        obtain ⟨s,t,w⟩ := rule m hm
        exact mem_directLongSiftedInterval.mpr ⟨s,t,isRough_iff_avoidsZeroForbidden.mp w⟩
      · intro i _ j _ e
        exact Int.ofNat_inj.mp e
    apply cap.trans
    unfold y δ
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    exact le_of_eq (by ring)
  have gap : ∀ m ∈ S, 2^(j*u) < t/P m - m/P m := by
    intro m a
    by_contra! e
    have v := (long m a).trans (Nat.pow_le_pow_left e E)
    rw [← pow_mul] at v
    have z : j*u*E < w := by
      unfold V at jw
      nlinarith
    exact (not_lt_of_ge (bw.trans v)) ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr z)
  have rough : ∀ m ∈ S, Rough m y := by
    intro m a
    right
    intro q pq d
    by_contra! e
    have v := (pre m a q pq d).trans_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left e D))
    unfold y at v
    rw [← pow_mul,mul_comm,← pow_succ] at v
    have z : j*D+1 ≤ w := by
      unfold V at jw
      nlinarith [Nat.zero_le (j*(u*E))]
    have l := (ok m a).1
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) z).trans
      (bw.trans (by omega)))) v
  have bound := long_row sparse hd ht tn height h S P gap rough ok
  rw [max_eq_right (show 1 ≤ n-t from bp)] at bound
  have wp : 0 < w := lt_of_lt_of_le (Nat.mul_pos jp vp) jw
  apply le_trans (show weight n S ≤ δ / ((n-t:ℕ):ℝ) by
    have nn : 0 ≤ weight n S := by unfold weight; positivity
    linarith)
  unfold fee δ
  change _ ≤ _ * (1 / ((n-t:ℕ):ℝ) / ((L:ℝ) + w))
  have z : (L:ℝ)+w ≤ 4*(V:ℝ)*j := by exact_mod_cast scale
  field_simp
  linarith only [z,mul_le_mul_of_nonneg_left z cp.le]

/-- The gap restriction is only imposed on edges whose parent is a root. -/
def PowerLink (n H E : ℕ) (U R : Finset ℕ) (m : ℕ) : Prop :=
  ∃ t ∈ insert n U, m < t ∧ ∃ p J : ℕ, (t ∈ R → n-t ≤ (t/p-m/p)^E) ∧
    p.Prime ∧ p ∣ m ∧ p ∣ t ∧ (n-m)/p ≤ 2^J ∧
    2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 p * p

/-- No bound on the number of roots or depth. Only direct children need sieving. -/
theorem power_residual (D E : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ H : ℕ, n ≤ 2^H →
      ∀ U R Bad : Finset ℕ, Bad ⊆ U \ R → U ⊆ Ico 1 n → Admissible n R →
      (∀ m ∈ (U \ R) \ Bad, PowerLink n H E U R m) →
      (∀ m ∈ (U \ R) \ Bad, LocalLink n H R m →
        ∀ q : ℕ, q.Prime → q ∣ m → n-m < 2*q^D) →
      weight n (U \ R) < 2 * weight n Bad + ε := by
  classical
  obtain ⟨C,cp,M,late⟩ := late_row D E
  obtain ⟨M',small⟩ := admissible_bill_small (ε/8/C) (by positivity)
  let L := max M M'
  let B : ℕ := 2^L
  let δ := ε / (8*((B:ℝ)+1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,row⟩ := sifted_row δ hd
  let Z := 2*Y^D
  refine ⟨2^(Z*Z)+1,?_⟩
  intro n hn' H height U R Bad subBad valid adm ok pre
  have large : Z*Z < H :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_lt_of_le (show 2^(Z*Z) < n by omega) height)
  have hn : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hn'
  have h : 0 < H := by omega
  let S := U \ R
  let G := S \ Bad
  let A := insert n (U ∩ R)
  have ex : ∀ m ∈ G, ∃ t p : ℕ, t ∈ insert n U ∧ (t ∈ R → n-t ≤ (t/p-m/p)^E) ∧ m < t ∧
      p.Prime ∧ p ∣ m ∧ p ∣ t ∧ ∃ J : ℕ, (n-m)/p ≤ 2^J ∧
        2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 p * p := by
    intro m a
    obtain ⟨t,b,l,p,J,z,c,d,e,f,g⟩ := ok m a
    exact ⟨t,p,b,z,l,c,d,e,J,f,g⟩
  choose! T P spec using ex
  let F := fun t => G.filter fun m => T m = t
  have maps : ∀ m ∈ G, T m ∈ A ∪ S := by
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
  have eq : weight n G = (∑ t ∈ A, weight n (F t)) + ∑ t ∈ S, weight n (F t) := by
    rw [← sum_union dis]
    exact (sum_fiberwise_of_maps_to maps (fun m => 1 / ((n-m:ℕ):ℝ))).symm
  have sz : ∀ t ∈ A, 0 < t ∧ t ≤ n ∧ t ∈ insert n R := by
    intro t a
    rcases mem_insert.mp a with e|w
    · subst t
      exact ⟨hn,le_rfl,mem_insert_self _ _⟩
    obtain ⟨u,v⟩ := mem_inter.mp w
    have := mem_Ico.mp (valid u)
    exact ⟨by omega,by omega,mem_insert_of_mem v⟩
  have passes : ∀ t ∈ A, ∀ m ∈ F t, ∀ q : ℕ, q.Prime → q ∣ m → n-m < 2*q^D := by
    intro t a m b
    obtain ⟨u,e⟩ := mem_filter.mp b
    apply pre m u
    obtain ⟨_,_,l,pr,d,g,J,v,w⟩ := spec m u
    exact ⟨T m,by rw [e]; exact (sz t a).2.2,l,P m,J,pr,d,g,v,w⟩
  have sift : ∀ t ∈ A, ∀ m ∈ F t, Rough m Y := by
    intro t at' m b
    obtain ⟨a,eqt⟩ := mem_filter.mp b
    obtain ⟨_,_,l,_,d,e,_J,_,cost⟩ := spec m a
    rw [eqt] at l e cost
    have tn := (sz t at').2.1
    have pl := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub e d)
    have low : H ≤ Nat.log 2 (P m) * (P m) := by
      apply le_trans _ cost
      have pos : 0 < 2 * max 1 (n-t) := by positivity
      exact (Nat.le_mul_of_pos_left H pos).trans (Nat.le_mul_of_pos_right _ (by omega))
    right
    intro q pq dq
    by_contra! le
    have small := (passes t at' m b q pq dq).trans_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left le D))
    have pz : (P m) ≤ Z := by unfold Z; omega
    exact (not_lt_of_ge (low.trans (Nat.mul_le_mul ((Nat.log_le_self _ _).trans pz) pz))) large
  let I := A.filter fun t => n-t < B
  have near : (∑ t ∈ I, weight n (F t)) ≤ ε/8 := by
    have count : I.card ≤ B := by
      rw [← card_range B]
      apply card_le_card_of_injOn (fun t => n-t)
      · intro t a
        exact mem_range.mpr (mem_filter.mp a).2
      · intro i a j b e
        have := (sz i (mem_filter.mp a).1).2.1
        have := (sz j (mem_filter.mp b).1).2.1
        change n-i=n-j at e
        omega
    calc
      _ ≤ ∑ _t ∈ I, δ := by
        apply sum_le_sum
        intro t b
        have a := (mem_filter.mp b).1
        obtain ⟨ht,tn,_⟩ := sz t a
        apply le_of_lt
        refine row n t H ht tn (tn.trans height) h (F t) P ?_ (sift t a)
        intro m v
        obtain ⟨u,e⟩ := mem_filter.mp v
        rw [← e]
        exact (spec m u).2.2
      _ ≤ ((B:ℝ)+1)*δ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show I.card ≤ B+1 by omega)) hd.le
      _ = ε/8 := by unfold δ; field_simp
  let O := A.filter fun t => ¬ n-t < B
  have far : (∑ t ∈ O, weight n (F t)) < ε/8 := by
    have sub : O ⊆ R := by
      intro t a
      obtain ⟨u,v⟩ := mem_filter.mp a
      rcases mem_insert.mp (sz t u).2.2 with e|w
      · have : 0 < B := by unfold B; positivity
        omega
      · exact w
    calc
      _ ≤ ∑ t ∈ O, C * fee L (n-t) := by
        apply sum_le_sum
        intro t b
        obtain ⟨a,v⟩ := mem_filter.mp b
        obtain ⟨ht,tn,_⟩ := sz t a
        refine late L (le_max_left _ _) n t H ht tn (tn.trans height) h
          (le_of_not_gt v) (F t) P ?_ (passes t a) ?_
        · intro m w
          obtain ⟨u,e⟩ := mem_filter.mp w
          rw [← e]
          exact (spec m u).2.1 (by rw [e]; exact sub b)
        · intro m w
          obtain ⟨u,e⟩ := mem_filter.mp w
          rw [← e]
          exact (spec m u).2.2
      _ ≤ C * bill n L R := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ cp.le
        exact sum_le_sum_of_subset_of_nonneg sub (by intros; unfold fee; positivity)
      _ < ε/8 := by
        rw [mul_comm]
        exact (lt_div_iff₀ cp).mp (small L (le_max_right _ _) n R adm)
  have first : (∑ t ∈ A, weight n (F t)) ≤ ε/4 := by
    rw [← sum_filter_add_sum_filter_not A (fun t => n-t < B)]
    exact (add_le_add near far.le).trans (by linarith)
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
        exact (spec m u).2.2)
    rwa [max_eq_right (by omega : 1 ≤ n-t)] at cost
  have split : weight n G + weight n Bad = weight n S := sum_sdiff subBad
  change weight n S < 2 * weight n Bad + ε
  linarith only [first,later,eq,he,split]

/-- In particular, no mass persists if every edge from a root has a power gap. -/
theorem power_vanishing (D E : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ H : ℕ, n ≤ 2^H →
      ∀ U R : Finset ℕ, U ⊆ Ico 1 n → Admissible n R →
      (∀ m ∈ U \ R, PowerLink n H E U R m) →
      (∀ m ∈ U \ R, LocalLink n H R m →
        ∀ q : ℕ, q.Prime → q ∣ m → n-m < 2*q^D) →
      weight n (U \ R) < ε := by
  obtain ⟨N,h⟩ := power_residual D E ε he
  refine ⟨N,?_⟩
  intro n hn H height U R valid adm links pre
  have v := h n hn H height U R ∅ (empty_subset _) valid adm
  rw [sdiff_empty] at v
  simpa [weight] using v links pre

/-- At distance one the edge is allowed. Moving the endpoint one step
breaks every power condition, even for a rough root and a sifted child. -/
theorem gap_boundary :
    PowerLink 52 6 1 {51} {51} 34 ∧
    Rough 51 2 ∧ LocalLink 53 6 {51} 34 ∧
    (∀ q : ℕ, q.Prime → q ∣ 34 → 53-34 < 2*q^5) ∧
    (∀ E : ℕ, ¬ PowerLink 53 6 E {51} {51} 34) := by
  refine ⟨⟨51,by simp,by decide,17,0,fun _ => by decide,by decide,by decide,
    by decide,by decide,by decide⟩,Or.inr ?_,
    ⟨51,by simp,by decide,17,0,by decide,by decide,by decide,by decide,by decide⟩,?_,?_⟩
  · intro q pq d
    have := pq.two_le
    by_contra! h
    have : q = 2 := by omega
    subst q
    exact (by decide : ¬ 2 ∣ 51) d
  · intro q pq _
    exact lt_of_lt_of_le (by decide : 53-34 < 2*2^5)
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left pq.two_le 5))
  · rintro E ⟨t,u,_,p,_J,g,pr,d,e,_⟩
    simp only [mem_insert,mem_singleton] at u
    rcases u with rfl|rfl
    · have v := Nat.dvd_gcd d e
      have one : Nat.gcd 34 53 = 1 := by decide
      rw [one] at v
      exact pr.not_dvd_one v
    · have v : p ∣ 17 := Nat.dvd_sub e d
      have eq := ((by decide : Nat.Prime 17).dvd_iff_eq pr.ne_one).mp v
      subst p
      have bad : (2:ℕ) ≤ 1^E := g (by simp)
      simp at bad

end Erdos460.IntermediateLoss
#print axioms Erdos460.IntermediateLoss.long_row
#print axioms Erdos460.IntermediateLoss.late_row
#print axioms Erdos460.IntermediateLoss.power_vanishing
#print axioms Erdos460.IntermediateLoss.power_residual
#print axioms Erdos460.IntermediateLoss.gap_boundary
