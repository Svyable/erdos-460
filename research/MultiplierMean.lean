import research.CriticalStrip
import research.LinearLocal

open Finset
namespace Erdos460.IntermediateLoss

/-- One mark, one prime, one multiplier. The endpoint varies, and the
largest endpoint controls the number of possible residual offsets,
including zero. -/
private theorem endpoint_count {m p k j : ℕ} (S : Finset ℕ)
    (rule : ∀ n ∈ S, m + k*p ≤ n ∧
      2 * max 1 (n-(m+k*p)) * Nat.log 2 m * (j+1) ≤ Nat.log 2 p * p) :
    S.card * Nat.log 2 m * (j+1) ≤ Nat.log 2 p * p := by
  rcases S.eq_empty_or_nonempty with e|ne
  · simp [e]
  let a := m+k*p
  obtain ⟨x,hx,top⟩ := exists_max_image S id ne
  have count : S.card ≤ 2 * max 1 (x-a) := by
    rw [← card_range (2 * max 1 (x-a))]
    apply card_le_card_of_injOn (fun n => n-a)
    · intro n hn
      have h : n ≤ x := top n hn
      apply mem_range.mpr
      change n-a < 2 * max 1 (x-a)
      omega
    · intro u hu v hv e
      have l : a ≤ u := (rule u hu).1
      have r : a ≤ v := (rule v hv).1
      change u-a = v-a at e
      omega
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ count)).trans (rule x hx).2

/-- For a single translated integer, every multiplier in the same band
shares the log budget of that integer. No assumptions on the parents. -/
theorem mark_band {m B j : ℕ} (hm : 1 < m) (hb : 2 ≤ B)
    (S : Finset ℕ) (P K : ℕ → ℕ)
    (rule : ∀ n ∈ S, (P n).Prime ∧ P n ∣ m ∧ B^j ≤ K n ∧ K n < B^(j+1) ∧
      m + K n * P n ≤ n ∧
      2 * max 1 (n-(m+K n*P n)) * Nat.log 2 m * (j+1) ≤ Nat.log 2 (P n) * P n) :
    (∑ n ∈ S, 1 / ((n-m:ℕ):ℝ)) ≤ (B:ℝ) / ((j:ℝ)+1) := by
  have mp : 0 < m := by omega
  have bp : 0 < B := by omega
  have lh := Nat.log_pos (by decide : 1 < 2) hm
  let L := Nat.log 2 m
  have lp : (0:ℝ) < L := by exact_mod_cast lh
  have pr : ∀ p ∈ S.image P, p.Prime ∧ p ∣ m := by
    intro p a
    obtain ⟨n,b,rfl⟩ := mem_image.mp a
    exact ⟨(rule n b).1,(rule n b).2.1⟩
  have bits : ∑ p ∈ S.image P, Nat.log 2 p ≤ L := by
    have dvd : (∏ p ∈ S.image P, p) ∣ m :=
      prod_primes_dvd _ (fun p a => (pr p a).1.prime) (fun p a => (pr p a).2)
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    rw [← prod_pow_eq_pow_sum]
    calc
      _ ≤ ∏ p ∈ S.image P, p := prod_le_prod (fun p a => Nat.pow_log_le_self 2 (pr p a).1.ne_zero)
      _ ≤ m := Nat.le_of_dvd mp dvd
  have maps : ∀ n ∈ S, P n ∈ S.image P := fun _ a => mem_image_of_mem P a
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ lp
  rw [← sum_fiberwise_of_maps_to maps,sum_mul,sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bits :
    ((∑ p ∈ S.image P, Nat.log 2 p : ℕ) : ℝ) ≤ L) (by positivity : (0:ℝ) ≤ B))
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro p a
  have hp := (pr p a).1.pos
  let T := S.filter fun n => P n = p
  have km : ∀ n ∈ T, K n ∈ range (B^(j+1)) := fun n b =>
    mem_range.mpr (rule n (mem_filter.mp b).1).2.2.2.1
  have count : T.card * L * (j+1) ≤ B^(j+1) * Nat.log 2 p * p := by
    have split : (∑ k ∈ range (B^(j+1)), (T.filter fun n => K n = k).card) = T.card := by
      simpa using sum_fiberwise_of_maps_to km (fun _ => (1:ℕ))
    rw [← split,sum_mul,sum_mul]
    calc
      _ ≤ ∑ _k ∈ range (B^(j+1)), Nat.log 2 p * p := by
        apply sum_le_sum
        intro k _
        apply endpoint_count (m := m) (k := k)
        intro n b
        obtain ⟨u,e⟩ := mem_filter.mp b
        obtain ⟨v,f⟩ := mem_filter.mp u
        rw [← e,← f]
        exact (rule n v).2.2.2.2
      _ = _ := by rw [sum_const,card_range,smul_eq_mul,mul_assoc]
  have cost : (∑ n ∈ T, 1 / ((n-m:ℕ):ℝ)) ≤ (T.card:ℝ) / ((B:ℝ)^j*p) := by
    calc
      _ ≤ ∑ _n ∈ T, 1 / ((B:ℝ)^j*p) := by
        apply sum_le_sum
        intro n b
        obtain ⟨u,e⟩ := mem_filter.mp b
        obtain ⟨_,_,l,_,g,_⟩ := rule n u
        rw [e] at g
        have d := Nat.mul_le_mul_right p l
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (show B^j*p ≤ n-m by omega)
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right cost (by positivity : 0 ≤ (j:ℝ)+1)) lp.le)
  have cast : (T.card:ℝ) * L * ((j:ℝ)+1) ≤ (B:ℝ)^(j+1) * (Nat.log 2 p:ℝ) * p := by
    exact_mod_cast count
  rw [pow_succ] at cast
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [cast]

open ErdosAverageCertificates in
private theorem rough_rate :
    ∃ u r : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ N s : ℕ, r ≤ s → 0 < s → (2^s)^u ≤ N →
      ∀ T : Finset ℕ, T ⊆ Icc 1 N → (∀ m ∈ T, Rough m (2^s)) →
        (T.card:ℝ) ≤ c * N / s := by
  obtain ⟨u,r,est⟩ := translatedRoughAsymptotic 1 (by norm_num)
  let c := Real.exp (-Real.eulerMascheroniConstant) + 1
  have cp : 0 < c := by unfold c; positivity
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨u,r,c / Real.log 2,by positivity,?_⟩
  intro N s rs _sp sz T valid rough
  have ys : r ≤ 2^s := rs.trans Nat.lt_two_pow_self.le
  have cap : (T.card:ℝ) ≤ c*N/Real.log ((2^s:ℕ):ℝ) := by
    apply le_trans _ (est 1 N (2^s) ys sz).2
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun m : ℕ => (m:ℤ))
    · intro m a
      have := mem_Icc.mp (valid a)
      change (m:ℤ) ∈ directLongSiftedInterval 1 N (primesUpTo (2^s)) zeroForbiddenResidues
      exact mem_directLongSiftedInterval.mpr ⟨by omega,by omega,
        isRough_iff_avoidsZeroForbidden.mp (rough m a)⟩
    · intro i _ k _ e
      exact Int.ofNat_inj.mp e
  apply cap.trans
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  exact le_of_eq (by ring)

-- End sieve

private theorem telescope {L j : ℕ} (hl : 0 < L) :
    1 / ((max (L*L) j : ℕ) : ℝ) * (1 / ((j:ℝ)+1)) ≤
      4 / ((L:ℝ)+j) - 4 / ((L:ℝ)+(j+1)) := by
  let s := max (L*L) j
  have pos : 0 < s := by unfold s; positivity
  have h : (L+j)*(L+(j+1)) ≤ 4*s*(j+1) := by
    by_cases small : j < L
    · have a := Nat.mul_le_mul (show L+j ≤ 2*L by omega) (show L+(j+1) ≤ 2*L by omega)
      have b : L*L ≤ s := le_max_left _ _
      nlinarith [Nat.le_mul_of_pos_right s (Nat.succ_pos j)]
    · have a := Nat.mul_le_mul (show L+j ≤ 2*j by omega) (show L+(j+1) ≤ 2*(j+1) by omega)
      have b := Nat.mul_le_mul_right (j+1) (show j ≤ s from le_max_right _ _)
      nlinarith
  have z : ((L:ℝ)+j)*(L+(j+1)) ≤ 4*(s:ℝ)*(j+1) := by exact_mod_cast h
  change 1 / (s:ℝ) * _ ≤ _
  field_simp
  linarith only [z]

/-- A chosen first edge with its actual multiplier, independent of
the number of parents or the value of the admissible height. -/
def Entry (n m p k : ℕ) : Prop :=
  p.Prime ∧ p ∣ m ∧ 0 < k ∧ m+k*p ≤ n ∧
    2 * max 1 (n-(m+k*p)) * Nat.log 2 m * (Nat.log 2 k+1) ≤ Nat.log 2 p * p

theorem entry_of_link {n H m : ℕ} {R : Finset ℕ} (height : n ≤ 2^H)
    (valid : R ⊆ Ico 1 n) (edge : LocalLink n H R m) :
    ∃ p k : ℕ, Entry n m p k := by
  obtain ⟨t,a,l,p,J,pr,d,g,j,c⟩ := edge
  have tn : t ≤ n := by
    rcases mem_insert.mp a with e|b
    · omega
    · exact (mem_Ico.mp (valid b)).2.le
  have eq := Nat.div_mul_cancel (Nat.dvd_sub g d)
  let k := (t-m)/p
  have e : m+k*p = t := by unfold k; omega
  have kp : 0 < k := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub g d)) pr.pos
  have kj : k ≤ 2^J := (Nat.div_le_div_right (by omega : t-m ≤ n-m)).trans j
  have lj : Nat.log 2 k ≤ J := (Nat.log_mono_right kj).trans (Nat.log_pow (by decide) J).le
  have lm : Nat.log 2 m ≤ H :=
    (Nat.log_mono_right ((show m ≤ n by omega).trans height)).trans (Nat.log_pow (by decide) H).le
  refine ⟨p,k,pr,d,kp,e.le.trans tn,?_⟩
  rw [e]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ lm) (Nat.add_le_add_right lj 1)).trans c

/-- All multipliers together, with a common lower cutoff on child ages.
The right side is independent of the number or weight of the roots. -/
theorem entry_mean (D : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℕ, ∀ N : ℕ, ∀ V : ℕ → Finset ℕ,
      (∀ n ∈ Icc 1 N, ∀ m ∈ V n, m ∈ Ico 1 n ∧ A ≤ n-m ∧
        (∀ q : ℕ, q.Prime → q ∣ m → n-m < 2*q^D) ∧ ∃ p k, Entry n m p k) →
      (∑ n ∈ Icc 1 N, weight n (V n)) ≤ ε*N := by
  classical
  obtain ⟨u,r,c,cp,rate⟩ := rough_rate
  let B := 2^(u+D+1)
  have hb : 2 ≤ B := by
    unfold B
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨l,hl⟩ := exists_nat_gt (4*c*B/ε)
  let L := l+r+1
  have lp : 0 < L := by unfold L; omega
  have lr : r ≤ L*L := (show r ≤ L by unfold L; omega).trans (Nat.le_mul_of_pos_right _ lp)
  refine ⟨2*B^(L*L),?_⟩
  intro N V ok
  let I := Icc 1 N
  let S := fun m => I.filter fun n => m ∈ V n
  have ex : ∀ m ∈ I, ∀ n ∈ S m, ∃ p k, Entry n m p k := by
    intro m _ n a
    obtain ⟨h,v⟩ := mem_filter.mp a
    exact (ok n h m v).2.2.2
  choose! P K spec using ex
  let g := fun m n => Nat.log B (K m n)
  let F := fun j m => (S m).filter fun n => g m n = j
  have dom : ∀ m ∈ I, ∀ n ∈ S m, g m n ∈ range (N+1) := by
    intro m a n b
    obtain ⟨pr,_,_,e,_⟩ := spec m a n b
    have h := (mem_Icc.mp (mem_filter.mp b).1).2
    have z := Nat.le_mul_of_pos_right (K m n) pr.pos
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.log_le_self B (K m n)).trans (by omega)))
  have transpose :
      (∑ n ∈ I, weight n (V n)) =
        ∑ j ∈ range (N+1), ∑ m ∈ I, ∑ n ∈ F j m, 1 / ((n-m:ℕ):ℝ) := by
    rw [sum_comm (s := range (N+1))]
    calc
      _ = ∑ n ∈ I, ∑ m ∈ I, if m ∈ V n then 1 / ((n-m:ℕ):ℝ) else 0 := by
        apply sum_congr rfl
        intro n a
        have sub : V n ⊆ I := by
          intro m b
          have := mem_Ico.mp (ok n a m b).1
          have := mem_Icc.mp a
          exact mem_Icc.mpr (by omega)
        rw [← sum_filter,show (I.filter fun m => m ∈ V n) = V n by ext; simp; exact fun h => sub h]
        rfl
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro m a
        rw [← sum_filter]
        exact (sum_fiberwise_of_maps_to (dom m a) (fun n => 1 / ((n-m:ℕ):ℝ))).symm
  let T := fun j => I.filter fun m => (F j m).Nonempty
  have each : ∀ j : ℕ, (∑ m ∈ I, ∑ n ∈ F j m, 1 / ((n-m:ℕ):ℝ)) ≤
      c*N*B * (4 / ((L:ℝ)+j) - 4 / ((L:ℝ)+(j+1))) := by
    intro j
    let s := max (L*L) j
    have sp : 0 < s := by unfold s; positivity
    have facts : ∀ m ∈ I, ∀ n ∈ F j m, 2*B^s ≤ n-m ∧ Rough m (2^s) := by
      intro m a n b
      obtain ⟨v,e⟩ := mem_filter.mp b
      obtain ⟨h,w⟩ := mem_filter.mp v
      obtain ⟨_,age,pre,_⟩ := ok n h m w
      obtain ⟨pr,_,kp,fit,_⟩ := spec m a n v
      have low : B^j ≤ K m n := by rw [← e]; exact Nat.pow_log_le_self B kp.ne'
      have old : 2*B^s ≤ n-m := by
        rcases le_total j (L*L) with le|le
        · rwa [show s = L*L from max_eq_left le]
        rw [show s = j from max_eq_right le,mul_comm]
        have := Nat.mul_le_mul low pr.two_le
        omega
      refine ⟨old,Or.inr ?_⟩
      intro q pq dq
      by_contra! sm
      have z : q^D ≤ B^s := by
        apply (Nat.pow_le_pow_left sm D).trans
        rw [pow_right_comm]
        exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show D ≤ u+D+1 by omega)) s
      exact (not_lt_of_ge ((Nat.mul_le_mul_left 2 z).trans old)) (pre q pq dq)
    have size : ((T j).card:ℝ) ≤ c*N/s := by
      rcases (T j).eq_empty_or_nonempty with e|ne
      · rw [e,card_empty,Nat.cast_zero]; positivity
      obtain ⟨m,a⟩ := ne
      obtain ⟨b,n,v⟩ := mem_filter.mp a
      have age := (facts m b n v).1
      have nn := (mem_Icc.mp (mem_filter.mp (mem_filter.mp v).1).1).2
      have fit : (2^s)^u ≤ N := by
        rw [pow_right_comm]
        apply (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show u ≤ u+D+1 by omega)) s).trans
        change B^s ≤ N
        omega
      apply rate N s (lr.trans (le_max_left _ _)) sp fit _ (filter_subset _ _)
      intro i a
      obtain ⟨b,n,v⟩ := mem_filter.mp a
      exact (facts i b n v).2
    calc
      _ = ∑ m ∈ T j, ∑ n ∈ F j m, 1 / ((n-m:ℕ):ℝ) := by
        symm
        apply sum_subset (filter_subset _ _)
        intro i a b
        have no : ¬ (F j i).Nonempty := fun e => b (mem_filter.mpr ⟨a,e⟩)
        rw [not_nonempty_iff_eq_empty.mp no,sum_empty]
      _ ≤ ∑ _m ∈ T j, (B:ℝ)/((j:ℝ)+1) := by
        apply sum_le_sum
        intro m a
        obtain ⟨b,n,v⟩ := mem_filter.mp a
        have hm : 1 < m := by
          have pr := spec m b n (mem_filter.mp v).1
          exact pr.1.two_le.trans (Nat.le_of_dvd (mem_Icc.mp b).1 pr.2.1)
        apply mark_band hm hb _ (P m) (K m)
        intro x hx
        obtain ⟨u',e⟩ := mem_filter.mp hx
        obtain ⟨pr,d,kp,fit,cost⟩ := spec m b x u'
        have lo : B^j ≤ K m x := by rw [← e]; exact Nat.pow_log_le_self B kp.ne'
        have hi : K m x < B^(j+1) := by rw [← e]; exact Nat.lt_pow_succ_log_self hb _
        have jle := Nat.le_log_of_pow_le (by decide : 1 < 2)
          ((Nat.pow_le_pow_left hb j).trans lo)
        exact ⟨pr,d,lo,hi,fit,(Nat.mul_le_mul_left _ (Nat.add_le_add_right jle 1)).trans cost⟩
      _ ≤ c*N/s * (B/((j:ℝ)+1)) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right size (by positivity)
      _ = c*N*B * (1/(s:ℝ) * (1 / ((j:ℝ)+1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (telescope (j := j) lp) (by positivity)
  rw [transpose]
  apply le_trans (sum_le_sum fun j _ => each j)
  let f := fun j : ℕ => 4 / ((L:ℝ)+j)
  rw [← mul_sum]
  have eq : (∑ j ∈ range (N+1), (4 / ((L:ℝ)+j) - 4 / ((L:ℝ)+(j+1)))) =
      f 0 - f (N+1) := by
    rw [← sum_range_sub' f]
    simp only [f,Nat.cast_add,Nat.cast_one]
  rw [eq]
  have z : 4*c*B ≤ (L:ℝ)*ε := (div_le_iff₀ he).mp (hl.le.trans (Nat.cast_le.mpr
    (show l ≤ L by unfold L; omega)))
  have fn : 0 ≤ f (N+1) := by unfold f; positivity
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ fn)
    (by positivity : (0:ℝ) ≤ c*N*B))
  simp only [f,Nat.cast_zero,add_zero]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α := ℝ) N)]

/-- Isolate the direct generation. Later generations need no sieve. -/
theorem direct_half {n H : ℕ} {U R : Finset ℕ} (h : 0 < H) (height : n ≤ 2^H)
    (valid : U ⊆ Ico 1 n)
    (edges : ∀ m ∈ U \ R, LocalLink n H U m) :
    ∃ V ⊆ U \ R, weight n (U \ R) ≤ 2 * weight n V ∧
      ∀ m ∈ V, LocalLink n H R m := by
  classical
  let S := U \ R
  let V := S.filter (LocalLink n H R)
  have sub : V ⊆ S := filter_subset _ _
  refine ⟨V,sub,?_,fun _ a => (mem_filter.mp a).2⟩
  have ex : ∀ m ∈ S \ V, ∃ t p : ℕ, t ∈ S ∧ m < t ∧
      p.Prime ∧ p ∣ m ∧ p ∣ t ∧ ∃ J : ℕ, (n-m)/p ≤ 2^J ∧
        2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 p * p := by
    intro m a
    obtain ⟨u,v⟩ := mem_sdiff.mp a
    obtain ⟨t,b,l,p,J,c,d,e,f,g⟩ := edges m u
    have no : t ∉ insert n R := fun w =>
      v (mem_filter.mpr ⟨u,t,w,l,p,J,c,d,e,f,g⟩)
    simp only [mem_insert,not_or] at no
    exact ⟨t,p,mem_sdiff.mpr ⟨(mem_insert.mp b).resolve_left no.1,no.2⟩,l,c,d,e,J,f,g⟩
  choose! T P spec using ex
  have later : 2 * weight n (S \ V) ≤ weight n S := by
    have maps : ∀ m ∈ S \ V, T m ∈ S := fun m a => (spec m a).1
    unfold weight
    rw [← sum_fiberwise_of_maps_to maps,mul_sum]
    apply sum_le_sum
    intro t a
    have sz := mem_Ico.mp (valid (mem_sdiff.mp a).1)
    have cost := local_row (H := H) (t := t) (n := n) (by omega) sz.2.le
      (sz.2.le.trans height) h ((S \ V).filter fun m => T m = t) P (by
        intro m b
        obtain ⟨u,e⟩ := mem_filter.mp b
        rw [← e]
        exact (spec m u).2)
    rwa [max_eq_right (by omega : 1 ≤ n-t)] at cost
  have split : weight n (S \ V) + weight n V = weight n S := sum_sdiff sub
  change weight n S ≤ 2 * weight n V
  linarith only [later,split]

/-- An endpoint may choose the entire forest and height adversarially.
There is no bound on the number, weight or common factors of roots. -/
def HeavyForest (D : ℕ) (η : ℝ) (n : ℕ) : Prop :=
  ∃ H : ℕ, n ≤ 2^H ∧ ∃ U R : Finset ℕ, R ⊆ U ∧ U ⊆ Ico 1 n ∧
    (∀ m ∈ U \ R, LocalLink n H U m) ∧
    (∀ m ∈ U \ R, LocalLink n H R m →
      ∀ q : ℕ, q.Prime → q ∣ m → n-m < 2*q^D) ∧ η ≤ weight n (U \ R)

/-- Uniform upper density zero for endpoints supporting a heavy forest. -/
theorem heavy_density_zero (D : ℕ) (η ε : ℝ) (hp : 0 < η) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ E ⊆ Icc 1 N, (∀ n ∈ E, HeavyForest D η n) →
      (E.card:ℝ) ≤ ε * N := by
  classical
  obtain ⟨A,avg⟩ := entry_mean D (η*ε/4) (by positivity)
  let X : ℕ := 2^(A*A)
  obtain ⟨N₀,big⟩ := exists_nat_gt ((X:ℝ)*2/ε)
  refine ⟨N₀,?_⟩
  intro N hn E sub hits
  let T := E \ Icc 1 X
  have ex : ∀ n ∈ T, ∃ V : Finset ℕ, η ≤ 2 * weight n V ∧
      ∀ m ∈ V, m ∈ Ico 1 n ∧ A ≤ n-m ∧
        (∀ q : ℕ, q.Prime → q ∣ m → n-m < 2*q^D) ∧ ∃ p k, Entry n m p k := by
    intro n a
    obtain ⟨b,c⟩ := mem_sdiff.mp a
    obtain ⟨H,height,U,R,r,v,edges,pre,w⟩ := hits n b
    have large : A*A < H := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      apply lt_of_lt_of_le _ height
      exact lt_of_not_ge fun e => c (mem_Icc.mpr ⟨(mem_Icc.mp (sub b)).1,e⟩)
    obtain ⟨V,s,half,direct⟩ := direct_half (by omega : 0 < H) height v edges
    refine ⟨V,w.trans half,?_⟩
    intro m i
    have old := link_age v (edges m (s i))
    refine ⟨v (mem_sdiff.mp (s i)).1,?_,pre m (s i) (direct m i),
      entry_of_link height (r.trans v) (direct m i)⟩
    by_contra! l
    exact (not_le_of_gt large) (old.trans (Nat.mul_le_mul l.le l.le))
  choose! W spec using ex
  let V := fun n => if n ∈ T then W n else ∅
  have bound := avg N V (by
    intro n _ m a
    by_cases b : n ∈ T
    · exact (spec n b).2 m (by simpa [V,b] using a)
    · simp [V,b] at a)
  have tail : (T.card:ℝ) * η ≤ 2 * (η*ε/4 * N) := by
    calc
      _ = ∑ _n ∈ T, η := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ n ∈ T, 2 * weight n (V n) := by
        apply sum_le_sum
        intro n a
        simpa [V,a] using (spec n a).1
      _ ≤ ∑ n ∈ Icc 1 N, 2 * weight n (V n) := by
        apply sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans sub)
        intro n _ _
        unfold weight
        positivity
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left bound (by norm_num)
  have count : E.card ≤ T.card + X := by
    have z := card_sdiff_add_card_inter E (Icc 1 X)
    have w : (E ∩ Icc 1 X).card ≤ X := (card_le_card inter_subset_right).trans (by simp)
    unfold T
    omega
  have init := (div_le_iff₀ he).mp (big.le.trans (Nat.cast_le.mpr hn))
  have z : (E.card:ℝ) ≤ (T.card:ℝ) + X := by exact_mod_cast count
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_right z hp.le,tail,mul_le_mul_of_nonneg_right init hp.le]

end Erdos460.IntermediateLoss
#print axioms Erdos460.IntermediateLoss.mark_band
#print axioms Erdos460.IntermediateLoss.entry_of_link
#print axioms Erdos460.IntermediateLoss.entry_mean
#print axioms Erdos460.IntermediateLoss.direct_half
#print axioms Erdos460.IntermediateLoss.heavy_density_zero
