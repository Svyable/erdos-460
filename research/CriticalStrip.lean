import research.SiftedLocal

open Finset
namespace Erdos460.IntermediateLoss

/-- Surviving direct links must come from deep roots with near-minimal
prime cost. The upper bound forces J < K for every feasible exponent. -/
def Critical (n H A K : ℕ) (R : Finset ℕ) (m : ℕ) : Prop :=
  ∃ t ∈ R, A < n-t ∧ m < t ∧ ∃ p J : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ t ∧
    (n-m)/p ≤ 2^J ∧ J < K ∧
    2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 p * p ∧
    Nat.log 2 p * p < 2 * max 1 (n-t) * H * (K+1)

/-- A row with slack in its bit budget can afford an inflated exponent.
This absorbs the fixed sieve error without losing the reciprocal age. -/
theorem slack_row (δ : ℝ) (hd : 0 < δ) :
    ∃ y K : ℕ, ∀ n t H : ℕ, 0 < t → t ≤ n → t ≤ 2^H → 0 < H →
    ∀ (S : Finset ℕ) (P : ℕ → ℕ),
    (∀ m ∈ S, m < t ∧ (P m).Prime ∧ P m ∣ m ∧ P m ∣ t ∧
      ∃ J : ℕ, (n-m)/P m ≤ 2^J ∧ K ≤ J ∧
        2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 (P m) * P m) →
    (∀ m ∈ S, Rough m y) → weight n S ≤ δ / ((max 1 (n-t) : ℕ) : ℝ) := by
  obtain ⟨y,X,xp,sparse⟩ := sparse_exists δ hd
  obtain ⟨K,hK⟩ := exists_nat_gt (((2^X:ℕ):ℝ)/δ)
  refine ⟨y,K,?_⟩
  intro n t H ht tn height h S P ok rough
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
  have bound : (B:ℝ) * H * weight n S ≤ δ * H := by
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
    obtain ⟨J,j,k,cost⟩ := (ok x sx).2.2.2.2
    rw [ex] at j cost
    have bill : weight n F ≤ (((2^X:ℕ):ℝ) + δ * ((J:ℝ)+1))/p := by
      apply multiples sparse hd xp hp (pr p a).2 tn
      intro m b
      obtain ⟨s,e⟩ := mem_filter.mp b
      obtain ⟨lt,_,d,_⟩ := ok m s
      rw [e] at d
      exact ⟨lt,d,rough m s,(big m b).trans j⟩
    apply le_trans (mul_le_mul_of_nonneg_left bill (by positivity : (0:ℝ) ≤ B * H))
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < p)]
    have vc : 2 * (B:ℝ) * H * ((J:ℝ)+1) ≤ (Nat.log 2 p:ℝ) * p := by
      unfold B
      exact_mod_cast cost
    have err : ((2^X:ℕ):ℝ) ≤ δ * ((J:ℝ)+1) := by
      rw [mul_comm]
      apply (div_le_iff₀ hd).mp
      exact hK.le.trans ((Nat.cast_le.mpr k).trans (by linarith))
    linarith only [mul_le_mul_of_nonneg_left err (by positivity : (0:ℝ) ≤ B * H),
      mul_le_mul_of_nonneg_left vc hd.le]
  change weight n S ≤ δ / (B:ℝ)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < B)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < H)
  linarith only [bound]

noncomputable def strip (n H A K : ℕ) (U R : Finset ℕ) : Finset ℕ := by
  classical
  exact (U \ R).filter (Critical n H A K R)

/-- The short quotient cutoff K depends only on δ, even when the
excluded prefix A grows. The fixed sieve depth may depend on A. -/
theorem strip_bound (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℕ, ∀ A : ℕ, ∃ Y : ℕ, ∀ n H : ℕ, 0 < n → 0 < H → n ≤ 2^H →
      ∀ U R : Finset ℕ, U ⊆ Ico 1 n →
      (∀ m ∈ U \ R, LocalLink n H U m) →
      (∀ m ∈ U \ R, LocalLink n H R m → Rough m Y) →
      weight n (U \ R) ≤ 2 * weight n (strip n H A K U R) +
        2 * δ * (1 + weight n (U ∩ R)) := by
  classical
  obtain ⟨y,K,long⟩ := slack_row δ hd
  refine ⟨K,?_⟩
  intro A
  obtain ⟨z,short⟩ := sifted_row (δ / ((A:ℝ)+1)) (by positivity)
  refine ⟨y+z,?_⟩
  intro n H hn h height U R valid ok sieve
  let S := U \ R
  let E := strip n H A K U R
  let D := S \ E
  let B := insert n (U ∩ R)
  have ex : ∀ m ∈ D, ∃ t p : ℕ, t ∈ insert n U ∧ m < t ∧
      p.Prime ∧ p ∣ m ∧ p ∣ t ∧ ∃ J : ℕ, (n-m)/p ≤ 2^J ∧
        2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 p * p := by
    intro m a
    obtain ⟨t,b,l,p,J,c,d,e,f,g⟩ := ok m (mem_sdiff.mp a).1
    exact ⟨t,p,b,l,c,d,e,J,f,g⟩
  choose! T P spec using ex
  let F := fun t => D.filter fun m => T m = t
  have maps : ∀ m ∈ D, T m ∈ B ∪ S := by
    intro m a
    rcases mem_insert.mp (spec m a).1 with e|u
    · exact mem_union.mpr (Or.inl (mem_insert.mpr (Or.inl e)))
    by_cases v : T m ∈ R
    · exact mem_union.mpr (Or.inl (mem_insert.mpr (Or.inr (mem_inter.mpr ⟨u,v⟩))))
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨u,v⟩))
  have dis : Disjoint B S := by
    rw [disjoint_left]
    intro m a b
    obtain ⟨u,v⟩ := mem_sdiff.mp b
    rcases mem_insert.mp a with e|w
    · have := (mem_Ico.mp (valid u)).2
      omega
    · exact v (mem_inter.mp w).2
  have eq : weight n D = (∑ t ∈ B, weight n (F t)) + ∑ t ∈ S, weight n (F t) := by
    rw [← sum_union dis]
    exact (sum_fiberwise_of_maps_to maps (fun m => 1 / ((n-m:ℕ):ℝ))).symm
  have first : (∑ t ∈ B, weight n (F t)) ≤ δ * (1 + weight n (U ∩ R)) := by
    calc
      _ ≤ ∑ t ∈ B, δ / ((max 1 (n-t) : ℕ) : ℝ) := by
        apply sum_le_sum
        intro t a
        have sz : 0 < t ∧ t ≤ n ∧ t ∈ insert n R := by
          rcases mem_insert.mp a with e|w
          · subst t
            exact ⟨hn,le_rfl,mem_insert_self _ _⟩
          obtain ⟨u,v⟩ := mem_inter.mp w
          have := mem_Ico.mp (valid u)
          exact ⟨by omega,by omega,mem_insert_of_mem v⟩
        have sift : ∀ m ∈ F t, Rough m (y+z) := by
          intro m b
          obtain ⟨u,e⟩ := mem_filter.mp b
          apply sieve m (mem_sdiff.mp u).1
          obtain ⟨_,l,p,d,g,J,v,w⟩ := spec m u
          exact ⟨T m,by rw [e]; exact sz.2.2,l,P m,J,p,d,g,v,w⟩
        by_cases near : n-t ≤ A
        · apply le_trans _ (div_le_div_of_nonneg_left hd.le
            (by positivity : (0:ℝ) < (max 1 (n-t) : ℕ))
            (by exact_mod_cast (show max 1 (n-t) ≤ A+1 by omega) :
              ((max 1 (n-t) : ℕ) : ℝ) ≤ (A:ℝ)+1))
          apply le_of_lt
          apply short n t H sz.1 sz.2.1 (sz.2.1.trans height) h (F t) P
          · intro m b
            obtain ⟨u,e⟩ := mem_filter.mp b
            rw [← e]
            exact (spec m u).2
          · intro m b
            exact (sift m b).imp_right fun w q pq dq => lt_of_le_of_lt (by omega) (w q pq dq)
        apply long n t H sz.1 sz.2.1 (sz.2.1.trans height) h (F t) P
        · intro m b
          obtain ⟨u,e⟩ := mem_filter.mp b
          have r : t ∈ R := (mem_insert.mp sz.2.2).resolve_left (by omega)
          have v := (spec m u).2
          rw [e] at v
          obtain ⟨l,pr,d,g,J,j,c⟩ := v
          refine ⟨l,pr,d,g, max J K,j.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)),
            le_max_right _ _,?_⟩
          rcases le_total K J with le|le
          · rwa [max_eq_left le]
          rw [max_eq_right le]
          by_contra! bad
          have lt : J < K := by
            by_contra! ge
            exact (not_lt_of_ge ((Nat.mul_le_mul_left _ (Nat.add_le_add_right ge 1)).trans c)) bad
          exact (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,t,r,by omega,l,
            P m,J,pr,d,g,j,lt,c,bad⟩)
        · intro m b
          exact (sift m b).imp_right fun w q pq dq => lt_of_le_of_lt (by omega) (w q pq dq)
      _ = _ := by
        have ne : n ∉ U ∩ R := fun a => (lt_irrefl n) (mem_Ico.mp (valid (mem_inter.mp a).1)).2
        unfold B weight
        rw [sum_insert ne,Nat.sub_self,max_eq_left (by decide : 0 ≤ 1),Nat.cast_one,
          div_one,mul_add,mul_one,mul_sum]
        congr 1
        apply sum_congr rfl
        intro t a
        have := (mem_Ico.mp (valid (mem_inter.mp a).1)).2
        rw [max_eq_right (by omega : 1 ≤ n-t),mul_one_div]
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
  have sub : E ⊆ S := filter_subset _ _
  have split : weight n D + weight n E = weight n S := sum_sdiff sub
  change weight n S ≤ 2 * weight n E + _
  linarith only [first,later,eq,split]

/-- One multiplier already carries a fixed fraction of any persistent
mass. K and the fraction are independent of the prefix and sieve power. -/
theorem one_multiplier (B ε : ℝ) (hb : 0 ≤ B) (he : 0 < ε) :
    ∃ K : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ A D : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ H : ℕ, n ≤ 2^H →
      ∀ U R : Finset ℕ, U ⊆ Ico 1 n → weight n (U ∩ R) ≤ B →
      (∀ m ∈ U \ R, LocalLink n H U m) →
      (∀ m ∈ U \ R, LocalLink n H R m →
        ∀ q : ℕ, q.Prime → q ∣ m → n-m < 2*q^D) →
      ε ≤ weight n (U \ R) →
      ∃ k : ℕ, 0 < k ∧ k ≤ 2^K ∧ ∃ V : Finset ℕ, V ⊆ U \ R ∧ η ≤ weight n V ∧
        ∀ m ∈ V, ∃ t ∈ R, A < n-t ∧ ∃ p J : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ t ∧
          t = m + k*p ∧ (n-m)/p ≤ 2^J ∧ J < K ∧
          2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 p * p ∧
          Nat.log 2 p * p < 2 * max 1 (n-t) * H * (K+1) := by
  classical
  let δ := ε / (4 * (1+B))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K,bound⟩ := strip_bound δ hd
  let I := Icc 1 (2^K : ℕ)
  have ip : 0 < (I.card:ℝ) := by
    exact_mod_cast card_pos.mpr (show I.Nonempty from ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.one_le_pow _ _ (by decide)⟩⟩)
  refine ⟨K, ε/4/I.card, by positivity, ?_⟩
  intro A D
  obtain ⟨Y,rows⟩ := bound A
  let Z := 2*Y^D
  refine ⟨2^(Z*Z)+1,?_⟩
  intro n hn H height U R valid mass edges pre heavy
  have large : Z*Z < H :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_lt_of_le (show 2^(Z*Z) < n by omega) height)
  have sieve : ∀ m ∈ U \ R, LocalLink n H R m → Rough m Y := by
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
  let E := strip n H A K U R
  have rich : ε/4 ≤ weight n E := by
    have b := rows n H (lt_of_lt_of_le (Nat.succ_pos _) hn) (by omega) height U R valid edges sieve
    have pay : 2 * δ * (1 + weight n (U ∩ R)) ≤ ε/2 := by
      apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right mass 1)
        (by positivity : (0:ℝ) ≤ 2 * δ))
      unfold δ
      have hp : 0 < 1+B := by positivity
      field_simp
      norm_num
    unfold E
    linarith only [b,pay,heavy]
  have cert : ∀ m ∈ E, ∃ k : ℕ, k ∈ I ∧ ∃ t ∈ R, A < n-t ∧
      ∃ p J : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ t ∧ t = m + k*p ∧
        (n-m)/p ≤ 2^J ∧ J < K ∧
        2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 p * p ∧
        Nat.log 2 p * p < 2 * max 1 (n-t) * H * (K+1) := by
    intro m a
    obtain ⟨t,r,age,lt,p,J,pr,d,g,j,small,cost,cap⟩ := (mem_filter.mp a).2
    have eq := Nat.div_mul_cancel (Nat.dvd_sub g d)
    have low := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub g d)
    have hi : (t-m)/p ≤ 2^K :=
      (Nat.div_le_div_right (by omega : t-m ≤ n-m)).trans
        (j.trans (Nat.pow_le_pow_right (by decide) small.le))
    exact ⟨(t-m)/p,mem_Icc.mpr ⟨Nat.div_pos low pr.pos,hi⟩,t,r,age,
      p,J,pr,d,g,by omega,j,small,cost,cap⟩
  choose! f spec using cert
  let V := fun k => E.filter fun m => f m = k
  have total : (∑ k ∈ I, weight n (V k)) = weight n E :=
    sum_fiberwise_of_maps_to (g := f) (fun m a => (spec m a).1) _
  obtain ⟨k,hk,big⟩ := exists_max_image I (fun k => weight n (V k))
    (card_pos.mp (by exact_mod_cast ip))
  obtain ⟨lo,hi⟩ := mem_Icc.mp hk
  refine ⟨k,lo,hi,V k,(filter_subset _ _).trans (filter_subset _ _),?_,?_⟩
  · rw [div_le_iff₀ ip,mul_comm]
    calc
      _ ≤ ∑ j ∈ I, weight n (V j) := by rw [total]; exact rich
      _ ≤ ∑ _j ∈ I, weight n (V k) := sum_le_sum big
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  · intro m a
    obtain ⟨u,e⟩ := mem_filter.mp a
    rw [← e]
    exact (spec m u).2

/-- Arbitrarily late sifted forests with a positive lower bound on
nonroot weight and only a weight budget on the roots. -/
def Persists (B : ℝ) (D : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ H : ℕ, n ≤ 2^H ∧
    ∃ U R : Finset ℕ, R ⊆ U ∧ U ⊆ Ico 1 n ∧ weight n R ≤ B ∧
      (∀ m ∈ U \ R, LocalLink n H U m) ∧
      (∀ m ∈ U \ R, LocalLink n H R m →
        ∀ q : ℕ, q.Prime → q ∣ m → n-m < 2*q^D) ∧ ε ≤ weight n (U \ R)

/-- A single generation with one fixed multiplier, entirely beyond A. -/
def Packet (B η : ℝ) (D K k A : ℕ) : Prop :=
  ∃ n ≥ A, ∃ H : ℕ, n ≤ 2^H ∧ ∃ V R : Finset ℕ,
    V ⊆ Ico 1 n ∧ R ⊆ Ico 1 n ∧ Disjoint V R ∧ weight n R ≤ B ∧ η ≤ weight n V ∧
    ∀ m ∈ V, (∀ q : ℕ, q.Prime → q ∣ m → n-m < 2*q^D) ∧
      ∃ t ∈ R, A < n-t ∧ ∃ p J : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ t ∧
        t = m + k*p ∧ (n-m)/p ≤ 2^J ∧ J < K ∧
        2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 p * p ∧
        Nat.log 2 p * p < 2 * max 1 (n-t) * H * (K+1)

/-- Exact persistence criterion. Both K and k precede the prefix quantifier. -/
theorem persists_iff_packet (B : ℝ) (hb : 0 ≤ B) (D : ℕ) :
    Persists B D ↔ ∃ K k : ℕ, 0 < k ∧ k ≤ 2^K ∧
      ∃ η : ℝ, 0 < η ∧ ∀ A : ℕ, Packet B η D K k A := by
  classical
  constructor
  · rintro ⟨ε,he,w⟩
    obtain ⟨K,η,hη,h⟩ := one_multiplier B ε hb he
    have all : ∀ A : ℕ, ∃ k ∈ Icc 1 (2^K : ℕ), Packet B η D K k A := by
      intro A
      obtain ⟨N,hn⟩ := h A D
      obtain ⟨n,large,H,height,U,R,sub,valid,mass,links,sieve,heavy⟩ := w (max N A)
      obtain ⟨k,lo,hi,V,v,rich,cert⟩ := hn n (by omega) H height U R valid
        (by rwa [inter_eq_right.mpr sub]) links sieve heavy
      refine ⟨k,mem_Icc.mpr ⟨lo,hi⟩,n,by omega,H,height,V,R,
        v.trans (sdiff_subset.trans valid),sub.trans valid,?_,mass,rich,?_⟩
      · exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp (v a)).2 b
      intro m a
      refine ⟨sieve m (v a) ?_,cert m a⟩
      obtain ⟨t,r,_,p,J,pr,d,g,e,j,_,c,_⟩ := cert m a
      have pos := Nat.mul_pos lo pr.pos
      exact ⟨t,mem_insert_of_mem r,by omega,p,J,pr,d,g,j,c⟩
    have pick : ∃ k ∈ Icc 1 (2^K : ℕ), ∀ A : ℕ, Packet B η D K k A := by
      by_contra! bad
      choose! cut fail using bad
      obtain ⟨k,hk,n,hn,H,hh,V,R,v,r,dis,mass,rich,cert⟩ :=
        all ((Icc 1 (2^K : ℕ)).sup cut)
      have le := le_sup (f := cut) hk
      apply fail k hk
      refine ⟨n,le.trans hn,H,hh,V,R,v,r,dis,mass,rich,?_⟩
      intro m a
      obtain ⟨s,t,b,l,wit⟩ := cert m a
      exact ⟨s,t,b,le.trans_lt l,wit⟩
    obtain ⟨k,hk,c⟩ := pick
    exact ⟨K,k,(mem_Icc.mp hk).1,(mem_Icc.mp hk).2,η,hη,c⟩
  · rintro ⟨K,k,lo,_,η,hη,pack⟩
    refine ⟨η,hη,?_⟩
    intro N
    obtain ⟨n,hn,H,hh,V,R,v,r,dis,mass,rich,cert⟩ := pack N
    have eq : (V ∪ R) \ R = V := by
      ext m
      simp only [mem_sdiff,mem_union]
      have h : m ∈ V → m ∉ R := fun a => disjoint_left.mp dis a
      tauto
    refine ⟨n,hn,H,hh,V ∪ R,R,subset_union_right,union_subset v r,mass,?_⟩
    rw [eq]
    refine ⟨?_,fun m a _ => (cert m a).1,rich⟩
    intro m a
    obtain ⟨t,b,_,p,J,pr,d,g,e,j,_,c,_⟩ := (cert m a).2
    have pos := Nat.mul_pos lo pr.pos
    exact ⟨t,mem_insert_of_mem (mem_union.mpr (Or.inr b)),by omega,p,J,pr,d,g,j,c⟩

end Erdos460.IntermediateLoss
#print axioms Erdos460.IntermediateLoss.slack_row
#print axioms Erdos460.IntermediateLoss.strip_bound
#print axioms Erdos460.IntermediateLoss.one_multiplier
#print axioms Erdos460.IntermediateLoss.persists_iff_packet
