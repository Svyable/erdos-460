import Oscillation
import ProblemSpec

open Finset
namespace Erdos460.IntermediateLoss

/-- Preliminary marks may already have been filtered by any shift test.
The only charges are fibers of the actual least prime divisor. -/
noncomputable def loss (n : ℕ) (U : Finset ℕ) : ℝ :=
  ∑ p ∈ (U \ roughSet n).image Nat.minFac,
    weight n ((U \ roughSet n).filter fun m => m.minFac = p)

theorem exact_loss (n : ℕ) (U : Finset ℕ) :
    weight n U - loss n U = weight n (U ∩ roughSet n) := by
  have fibers : loss n U = weight n (U \ roughSet n) := by
    unfold loss weight
    exact sum_fiberwise_of_maps_to (g := Nat.minFac)
      (fun _ hx => mem_image_of_mem Nat.minFac hx) _
  have diff : U \ roughSet n = U \ (U ∩ roughSet n) := by
    ext x; simp
  rw [fibers, diff, sub_eq_iff_eq_add, add_comm]
  unfold weight
  exact (sum_sdiff inter_subset_left).symm

theorem intermediate {n : ℕ} {U : Finset ℕ} {z : ℕ → ℕ}
    (pre : ∀ m ∈ U, m ∈ Ico 1 n ∧ Rough m (z m))
    {m : ℕ} (hm : m ∈ U \ roughSet n) :
    m.minFac.Prime ∧ m.minFac ∣ m ∧ z m < m.minFac ∧ m.minFac ≤ n-m := by
  classical
  obtain ⟨hu,hr⟩ := mem_sdiff.mp hm
  obtain ⟨hi,hz⟩ := pre m hu
  have bad : ¬ Rough m (n-m) := fun r => hr (mem_filter.mpr ⟨hi,r⟩)
  have ne : m ≠ 1 := fun e => bad (Or.inl e)
  have pr := Nat.minFac_prime ne
  have dvd := Nat.minFac_dvd m
  refine ⟨pr,dvd,(Or.resolve_left hz ne) _ pr dvd,?_⟩
  by_contra! lt
  exact bad (Or.inr fun p hp hd => lt.trans_le (Nat.minFac_le_of_dvd hp.two_le hd))

theorem close_of_surplus
    (supply : ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, ∃ U : Finset ℕ,
      C + loss n U < weight n U) (b : Bool) :
    ProblemSpec.RoughDiverges b ∧ ProblemSpec.FullDiverges b := by
  have h : ProblemSpec.RoughDiverges b := by
    intro C
    obtain ⟨K,hK⟩ := supply C
    refine ⟨K,?_⟩
    intro n hn A _
    obtain ⟨U,hU⟩ := hK n hn
    have h := lt_sub_iff_add_lt.mpr hU
    rw [exact_loss] at h
    apply h.trans_le
    unfold ProblemSpec.forcedWeight
    unfold weight
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intros; positivity
  exact ⟨h,ProblemSpec.full_yes_of_rough_yes b h⟩

theorem total_loss {n : ℕ} {U : Finset ℕ} {b : Bool} {A : Finset ℕ}
    (G : Greedy b n A) (reject : ∀ m ∈ U, m ∉ A) :
    loss n U = weight n U := by
  have e : U ∩ roughSet n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    obtain ⟨hu,hr⟩ := mem_inter.mp hm
    exact reject m hu (rough_forced G hr)
  have h := exact_loss n U
  rw [e,show weight n ∅ = 0 by simp [weight]] at h
  exact (sub_eq_zero.mp h).symm

private theorem dyadic (H : ℕ) :
    (∑ r ∈ range (2^H), 1 / ((r:ℝ)+1)) ≤ (H:ℝ)+1 := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [pow_succ, mul_two, sum_range_add]
    have tail : (∑ i ∈ range (2^H), 1 / (((2^H+i:ℕ):ℝ)+1)) ≤ 1 := by
      calc
        _ ≤ ∑ _i ∈ range (2^H), 1 / ((2:ℝ)^H) := by
          apply sum_le_sum
          intro i _
          rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
          exact one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) i)])
        _ = 1 := by
          rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
            mul_one_div,div_self (by positivity)]
    rw [Nat.cast_succ]
    linarith only [ih,tail]

/-- All scales together. At gap r = d-p every label divides n-r and
determines its mark. The selected primes need not be least factors. -/
theorem strip_cost {n H : ℕ} (h : 0 < H) (height : n ≤ 2^H)
    (S : Finset ℕ) (P : ℕ → ℕ)
    (ok : ∀ m ∈ S, 0 < m ∧ m < n ∧ (P m).Prime ∧ P m ∣ m ∧ P m ≤ n-m ∧
      H^2 * (n-m-P m+1) ≤ n-m) :
    weight n S ≤ 2 := by
  let gap := fun m => n-m-P m
  have maps : ∀ m ∈ S, gap m ∈ range (2^H) := by
    intro m a
    have := (ok m a).1
    have upper := (ok m a).2.1
    unfold gap
    exact mem_range.mpr (by omega)
  have bound (r : ℕ) : weight n (S.filter fun m => gap m = r) ≤
      1 / ((r:ℝ)+1) / H := by
    let T := S.filter fun m => gap m = r
    have rule : ∀ m ∈ T, (P m).Prime ∧ P m ∣ n-r ∧ n-r = m + P m ∧
        H^2 * (r+1) ≤ n-m := by
      intro m a
      obtain ⟨u,v⟩ := mem_filter.mp a
      obtain ⟨_,l,pr,d,b,w⟩ := ok m u
      unfold gap at v
      have e : n-r = m + P m := by omega
      exact ⟨pr,by rw [e]; exact dvd_add d (dvd_refl (P m)),e,by rwa [← v]⟩
    have inj : Set.InjOn P (T : Set ℕ) := by
      intro i a j b e
      have u := (rule i a).2.2.1
      have v := (rule j b).2.2.1
      omega
    have count : T.card ≤ H := by
      rcases T.eq_empty_or_nonempty with e|⟨m,a⟩
      · simp [e]
      have pos : 0 < n-r := by
        rw [(rule m a).2.2.1]
        have := (rule m a).1.pos
        omega
      have pr : ∀ p ∈ T.image P, p.Prime ∧ p ∣ n-r := by
        intro p hp
        obtain ⟨i,b,rfl⟩ := mem_image.mp hp
        exact ⟨(rule i b).1,(rule i b).2.1⟩
      have dvd : (∏ p ∈ T.image P, p) ∣ n-r :=
        prod_primes_dvd _ (fun p b => (pr p b).1.prime) (fun p b => (pr p b).2)
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      calc
        _ = ∏ _p ∈ T.image P, (2:ℕ) := by rw [prod_const,card_image_of_injOn inj]
        _ ≤ ∏ p ∈ T.image P, p := prod_le_prod (fun p b => (pr p b).1.two_le)
        _ ≤ n-r := Nat.le_of_dvd pos dvd
        _ ≤ 2^H := (Nat.sub_le n r).trans height
    calc
      _ ≤ ∑ _m ∈ T, 1 / ((H:ℝ)^2 * (r+1)) := by
        apply sum_le_sum
        intro m a
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (rule m a).2.2.2)
      _ ≤ (H:ℝ) * (1 / ((H:ℝ)^2 * (r+1))) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (by positivity)
      _ = _ := by
        have hp : (0:ℝ) < H := by positivity
        field_simp
  unfold weight
  rw [← sum_fiberwise_of_maps_to maps]
  apply (sum_le_sum (fun r _ => bound r)).trans
  rw [← sum_div,div_le_iff₀ (by positivity)]
  have one : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  linarith only [dyadic H,one]

/-- It suffices to escape every interior blocker. A mark with a
near-terminal prime is allowed regardless of its other prime factors. -/
theorem close_of_interior
    (supply : ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, ∃ H : ℕ, 0 < H ∧ n ≤ 2^H ∧
      ∃ U : Finset ℕ, C < weight n U ∧ ∀ m ∈ U, 0 < m ∧ m < n ∧
        (Rough m (n-m) ∨ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ n-m ∧
          H^2 * (n-m-p+1) ≤ n-m)) (b : Bool) :
    ProblemSpec.RoughDiverges b ∧ ProblemSpec.FullDiverges b := by
  classical
  apply close_of_surplus _ b
  intro C
  obtain ⟨K,hK⟩ := supply (C+2)
  refine ⟨K,?_⟩
  intro n hn
  obtain ⟨H,h,height,U,big,ok⟩ := hK n hn
  have ex : ∀ m ∈ U \ roughSet n, ∃ p : ℕ, 0 < m ∧ m < n ∧
      p.Prime ∧ p ∣ m ∧ p ≤ n-m ∧ H^2 * (n-m-p+1) ≤ n-m := by
    intro m hm
    obtain ⟨hu,hr⟩ := mem_sdiff.mp hm
    obtain ⟨a,d,r⟩ := ok m hu
    have bad : ¬ Rough m (n-m) :=
      fun w => hr (mem_filter.mpr ⟨mem_Ico.mpr ⟨a,d⟩,w⟩)
    obtain ⟨p,hp⟩ := r.resolve_left bad
    exact ⟨p,a,d,hp⟩
  choose! P hP using ex
  have bound := strip_cost h height (U \ roughSet n) P hP
  have eq : loss n U = weight n (U \ roughSet n) := by
    unfold loss weight
    exact sum_fiberwise_of_maps_to (g := Nat.minFac)
      (fun _ hx => mem_image_of_mem Nat.minFac hx) _
  refine ⟨U,?_⟩
  linarith only [eq,bound,big]

/-- A fixed center blocks the entire indicated age range in either scan. -/
theorem center_blocks {Q y : ℕ} (tall : y+2 < Q)
    (div : ∀ q : ℕ, 0 < q → q ≤ y → q ∣ Q)
    {b : Bool} {A : Finset ℕ} (G : Greedy b (Q+1) A)
    {m : ℕ} (lo : 2 ≤ Q-m) (hi : Q-m ≤ y) : m ∉ A := by
  classical
  have one : Q ∈ roughSet (Q+1) := by
    refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),Or.inr ?_⟩
    intro p hp _
    have := hp.two_le
    omega
  intro hm
  have cop := G.1.2 hm (rough_forced G one) (show m ≠ Q by omega)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show Q-m ≠ 1 by omega)
  have hQ := div p hp.pos ((Nat.le_of_dvd (by omega) hd).trans hi)
  have h := Nat.dvd_sub hQ hd
  rw [show Q-(Q-m) = m by omega] at h
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,h,hQ⟩) cop

/-- At every positive multiple Q of one period, an arbitrary bounded
deletion from the preliminary supply leaves arbitrarily large rejected
mass. The marks were forced two steps earlier. Their least factor is
exactly the final age minus one. -/
theorem masked_loss (H : ℕ) (h : 0 < H) (C B : ℝ) :
    ∃ y M : ℕ, 0 < M ∧ ∀ Q : ℕ, M ∣ Q → M ≤ Q →
      ∃ S : Finset ℕ,
        (∀ m ∈ S, m ∈ roughSet (Q-1) ∧ H < Q-m ∧ Q-m ≤ y ∧
          (Q-m).Prime ∧ Q-m ∣ m ∧
          ∀ b A, Greedy b (Q+1) A → m ∉ A) ∧
        ∀ F : Finset ℕ, weight (Q+1) F ≤ B → C < weight (Q+1) (S \ F) := by
  classical
  obtain ⟨y,hy⟩ := oddPrimeSum_unbounded (2*(C+B) + ∑ p ∈ range (H+1), 1/(p:ℝ))
  let P := (Icc 3 y).filter Nat.Prime
  let S := P \ (P ∩ range (H+1))
  have big : 2*(C+B) < ∑ p ∈ S, 1/(p:ℝ) := by
    have u := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ))
      (show P ∩ range (H+1) ⊆ range (H+1) from inter_subset_right) (by intros; positivity)
    have e := sum_sdiff (f := fun p : ℕ => 1/(p:ℝ))
      (show P ∩ range (H+1) ⊆ P from inter_subset_left)
    change _ < ∑ p ∈ P, 1/(p:ℝ) at hy
    unfold S
    linarith
  let M := (y+3).factorial
  refine ⟨y,M,Nat.factorial_pos _,?_⟩
  intro Q hMQ hM
  have tall : y+2 < Q := by
    have hh : y+3 ≤ M := Nat.self_le_factorial _
    omega
  have div : ∀ q : ℕ, 0 < q → q ≤ y → q ∣ Q :=
    fun q pos le => (Nat.dvd_factorial pos (by omega : q ≤ y+3)).trans hMQ
  have spec : ∀ p ∈ S, p.Prime ∧ H < p ∧ p ≤ y := by
    intro p a
    obtain ⟨u,v⟩ := mem_sdiff.mp a
    obtain ⟨b,c⟩ := mem_filter.mp u
    exact ⟨c,lt_of_not_ge fun l => v (mem_inter.mpr ⟨u,mem_range.mpr (by omega)⟩),
      (mem_Icc.mp b).2⟩
  let f := fun p => Q-p
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro p a q b e
    have := (spec p a).2.2
    have := (spec q b).2.2
    unfold f at e
    omega
  let T := S.image f
  refine ⟨T,?_,?_⟩
  · intro m hm
    obtain ⟨p,a,rfl⟩ := mem_image.mp hm
    obtain ⟨pr,l,u⟩ := spec p a
    have pm := Nat.dvd_sub (div p pr.pos u) (dvd_refl p)
    unfold f
    rw [show Q-(Q-p)=p by omega]
    refine ⟨mem_filter.mpr ⟨mem_Ico.mpr (by omega),Or.inr ?_⟩,l,u,pr,pm,?_⟩
    · intro q pq qm
      by_contra z
      have d := Nat.dvd_sub (div q pq.pos (by omega)) qm
      rw [show Q-(Q-p)=p by omega] at d
      have := (pr.dvd_iff_eq pq.ne_one).mp d
      omega
    · intro b A G
      exact center_blocks tall div G (by omega) (by omega)
  · have lower : (∑ p ∈ S, 1/(p:ℝ))/2 ≤ weight (Q+1) T := by
      unfold weight T
      rw [sum_image inj,sum_div]
      apply sum_le_sum
      intro p a
      obtain ⟨_,l,u⟩ := spec p a
      have hpR : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      rw [div_div,show Q+1-f p=p+1 by unfold f; omega,Nat.cast_add,Nat.cast_one]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    intro F hF
    have sub : weight (Q+1) (T ∩ F) ≤ weight (Q+1) F := by
      apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      intros; positivity
    have eq : weight (Q+1) (T \ F) + weight (Q+1) (T ∩ F) = weight (Q+1) T := by
      unfold weight
      have diff : T \ F = T \ (T ∩ F) := by ext x; simp
      rw [diff]
      exact sum_sdiff inter_subset_left
    linarith only [lower,big,hF,sub,eq]


/-- Sum the whole progression, including a singleton. The quotient is
injective because all the marks, not just their gaps, are multiples of p. -/
theorem progression_cost {n p J : ℕ} (hp : 0 < p) (S : Finset ℕ)
    (ok : ∀ m ∈ S, m < n ∧ p ∣ m ∧ p ≤ n-m ∧ (n-m)/p ≤ 2^J) :
    weight n S ≤ ((J:ℝ)+1)/p := by
  let f := fun m => (n-m)/p-1
  have bounds : ∀ m ∈ S, (f m+1)*p ≤ n-m ∧ n-m < (f m+1)*p+p := by
    intro m a
    have pos := Nat.div_pos (ok m a).2.2.1 hp
    have e := Nat.div_add_mod (n-m) p
    rw [mul_comm p] at e
    have := Nat.mod_lt (n-m) hp
    rw [show f m+1=(n-m)/p by unfold f; omega]
    omega
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro i a j b eq
    obtain ⟨li,di,_⟩ := ok i a
    obtain ⟨lj,dj,_⟩ := ok j b
    obtain ⟨u,v⟩ := bounds i a
    obtain ⟨s,t⟩ := bounds j b
    rw [eq] at u v
    rcases lt_trichotomy i j with l|l|l
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub dj di)
      omega
    · exact l
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub di dj)
      omega
  calc
    _ ≤ ∑ i ∈ range (2^J), 1 / ((i:ℝ)+1) / p := by
      unfold weight
      apply sum_le_sum_of_injOn f inj
      · apply image_subset_iff.mpr
        intro m a
        have := (ok m a).2.2.2
        have pos := Nat.div_pos (ok m a).2.2.1 hp
        unfold f
        exact mem_range.mpr (by omega)
      · intro m a
        rw [div_div]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (bounds m a).1)
      · intros; positivity
    _ ≤ _ := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (dyadic J) (by positivity)

/-- An arbitrary list of positive witness integers, chosen at the actual
endpoint. Each mark may choose a different prime and a different row.
A row with threshold L costs at most H(J+1)/L over all its primes. -/
theorem witness_cost {n H J : ℕ} (S rows : Finset ℕ)
    (P row V L : ℕ → ℕ)
    (size : ∀ i ∈ rows, 0 < V i ∧ V i ≤ 2^H ∧ 0 < L i)
    (ok : ∀ m ∈ S, row m ∈ rows ∧ m < n ∧ (P m).Prime ∧ P m ∣ m ∧
      P m ≤ n-m ∧ (n-m)/P m ≤ 2^J ∧ P m ∣ V (row m) ∧ L (row m) ≤ P m) :
    weight n S ≤ ∑ i ∈ rows, (H:ℝ)*((J:ℝ)+1)/L i := by
  have maps : ∀ m ∈ S, row m ∈ rows := fun m a => (ok m a).1
  unfold weight
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_le_sum
  intro i hi
  let T := S.filter fun m => row m = i
  obtain ⟨pos,height,lo⟩ := size i hi
  have rule : ∀ m ∈ T, m < n ∧ (P m).Prime ∧ P m ∣ m ∧ P m ≤ n-m ∧
      (n-m)/P m ≤ 2^J ∧ P m ∣ V i ∧ L i ≤ P m := by
    intro m a
    obtain ⟨b,e⟩ := mem_filter.mp a
    rw [← e]
    exact (ok m b).2
  have pr : ∀ p ∈ T.image P, p.Prime ∧ p ∣ V i ∧ L i ≤ p := by
    intro p a
    obtain ⟨m,b,rfl⟩ := mem_image.mp a
    obtain ⟨_,u,_,_,_,v,w⟩ := rule m b
    exact ⟨u,v,w⟩
  have count : (T.image P).card ≤ H := by
    have dvd : (∏ p ∈ T.image P, p) ∣ V i :=
      prod_primes_dvd _ (fun p b => (pr p b).1.prime) (fun p b => (pr p b).2.1)
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ = ∏ _p ∈ T.image P, (2:ℕ) := by simp
      _ ≤ ∏ p ∈ T.image P, p := prod_le_prod (fun p b => (pr p b).1.two_le)
      _ ≤ V i := Nat.le_of_dvd pos dvd
      _ ≤ 2^H := height
  have pm : ∀ m ∈ T, P m ∈ T.image P := fun _ a => mem_image_of_mem P a
  change (∑ m ∈ T, 1 / ((n-m:ℕ):ℝ)) ≤ _
  rw [← sum_fiberwise_of_maps_to pm]
  calc
    _ ≤ ∑ _p ∈ T.image P, ((J:ℝ)+1)/L i := by
      apply sum_le_sum
      intro p a
      apply le_trans _ (div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast lo : (0:ℝ) < L i) (by exact_mod_cast (pr p a).2.2 : (L i:ℝ) ≤ p))
      apply progression_cost (pr p a).1.pos
      intro m b
      obtain ⟨u,e⟩ := mem_filter.mp b
      obtain ⟨lt,_,d,l,r,_⟩ := rule m u
      rw [← e]
      exact ⟨lt,d,l,r⟩
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (by positivity)

/-- The multiplier is unrestricted. For the canonical choice r=d%p,
the same divisor of n-r is used for every multiple in that class. -/
def Early (n H m : ℕ) : Prop :=
  ∃ p r : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ n-m ∧ r < n ∧ p ∣ n-r ∧
    H*(H+1)*(H+1)*(r+1) ≤ p

theorem early_cost {n H : ℕ} (h : 0 < H) (height : n ≤ 2^H)
    (S : Finset ℕ) (ok : ∀ m ∈ S, m < n ∧ Early n H m) :
    weight n S ≤ 1 := by
  classical
  have ex : ∀ m ∈ S, ∃ p r : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ n-m ∧ r < n ∧ p ∣ n-r ∧
      H*(H+1)*(H+1)*(r+1) ≤ p := fun m a => (ok m a).2
  choose! P R spec using ex
  let L := fun i : ℕ => H*(H+1)*(H+1)*(i+1)
  have bill : weight n S ≤ ∑ i ∈ range n, (H:ℝ)*((H:ℝ)+1)/L i := by
    apply witness_cost (H := H) (J := H) S (range n) P R (fun i => n-i) L
    · intro i a
      have := mem_range.mp a
      exact ⟨by omega,(Nat.sub_le n i).trans height,by unfold L; positivity⟩
    · intro m a
      obtain ⟨pr,d,l,u,v,w⟩ := spec m a
      exact ⟨mem_range.mpr u,(ok m a).1,pr,d,l,
        (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans height),v,w⟩
  apply bill.trans
  calc
    _ = ∑ i ∈ range n, 1 / ((i:ℝ)+1) / ((H:ℝ)+1) := by
      apply sum_congr rfl
      intro i _
      unfold L
      push_cast
      have hp : (0:ℝ) < H := by positivity
      field_simp
    _ ≤ 1 := by
      rw [← sum_div,div_le_iff₀ (by positivity),one_mul]
      apply le_trans _ (dyadic H)
      exact sum_le_sum_of_subset_of_nonneg (range_mono height) (by intros; positivity)

theorem early_of_remainder {n H m p : ℕ} (hm : m < n)
    (pr : p.Prime) (d : p ∣ m) (l : p ≤ n-m)
    (small : H*(H+1)*(H+1)*((n-m)%p+1) ≤ p) : Early n H m := by
  have u := Nat.mod_lt (n-m) pr.pos
  refine ⟨p,(n-m)%p,pr,d,l,by omega,?_,small⟩
  have e := Nat.mod_add_div (n-m) p
  rw [show n-(n-m)%p=m+p*((n-m)/p) by omega]
  exact dvd_add d (dvd_mul_right _ _)

/-- A pointwise supply of marks each either rough or hit by at least
one early label suffices, even if other labels also hit that mark. -/
theorem close_of_early
    (supply : ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, ∃ H : ℕ, 0 < H ∧ n ≤ 2^H ∧
      ∃ U : Finset ℕ, C < weight n U ∧ ∀ m ∈ U, 0 < m ∧ m < n ∧
        (Rough m (n-m) ∨ Early n H m)) (b : Bool) :
    ProblemSpec.RoughDiverges b ∧ ProblemSpec.FullDiverges b := by
  classical
  apply close_of_surplus _ b
  intro C
  obtain ⟨K,hK⟩ := supply (C+1)
  refine ⟨K,?_⟩
  intro n hn
  obtain ⟨H,h,height,U,big,ok⟩ := hK n hn
  have bound : weight n (U \ roughSet n) ≤ 1 := by
    apply early_cost h height
    intro m hm
    obtain ⟨hu,hr⟩ := mem_sdiff.mp hm
    obtain ⟨a,d,r⟩ := ok m hu
    have bad : ¬ Rough m (n-m) :=
      fun w => hr (mem_filter.mpr ⟨mem_Ico.mpr ⟨a,d⟩,w⟩)
    exact ⟨d,r.resolve_left bad⟩
  have eq : loss n U = weight n (U \ roughSet n) := by
    unfold loss weight
    exact sum_fiberwise_of_maps_to (g := Nat.minFac)
      (fun _ hx => mem_image_of_mem Nat.minFac hx) _
  refine ⟨U,?_⟩
  linarith only [eq,bound,big]

/-- A link can end at a mark which itself has a link. -/
def Shared (K n H : ℕ) (U : Finset ℕ) (m : ℕ) : Prop :=
  ∃ t ∈ insert n U, m < t ∧ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ t ∧
    K*(H*(H+1)*max 1 (n-t)) ≤ p

theorem shared_cost {K n H : ℕ} (hk : 0 < K) (hn : 0 < n) (h : 0 < H) (height : n ≤ 2^H)
    {A S : Finset ℕ} (valid : A ⊆ Ico 1 n)
    (ok : ∀ m ∈ S, Shared K n H A m) :
    (K:ℝ) * weight n S ≤ 1 + weight n A := by
  classical
  let L := fun t : ℕ => K*(H*(H+1)*max 1 (n-t))
  have sz : ∀ t ∈ insert n A, 0 < t ∧ t ≤ n := by
    intro t a
    rcases mem_insert.mp a with e|u
    · omega
    · have := mem_Ico.mp (valid u)
      omega
  have ex : ∀ m ∈ S, ∃ t p : ℕ, t ∈ insert n A ∧ m < t ∧
      p.Prime ∧ p ∣ m ∧ p ∣ t ∧ L t ≤ p := by
    intro m a
    obtain ⟨t,b,l,p,c,d,e,f⟩ := ok m a
    exact ⟨t,p,b,l,c,d,e,f⟩
  choose! T P spec using ex
  have bill : weight n S ≤ ∑ t ∈ insert n A, (H:ℝ)*((H:ℝ)+1)/L t := by
    apply witness_cost (H := H) (J := H) S (insert n A) P T id L
    · intro t a
      obtain ⟨u,v⟩ := sz t a
      exact ⟨u,v.trans height,by unfold L; positivity⟩
    · intro m a
      obtain ⟨b,l,pr,d,e,f⟩ := spec m a
      have hi := (sz _ b).2
      have pd := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub e d)
      exact ⟨b,by omega,pr,d,by omega,
        (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans height),e,f⟩
  apply le_trans (mul_le_mul_of_nonneg_left bill (by positivity : (0:ℝ) ≤ K))
  rw [mul_sum]
  have ne : n ∉ A := fun a => (lt_irrefl n) (mem_Ico.mp (valid a)).2
  rw [sum_insert ne]
  apply add_le_add
  · unfold L
    rw [Nat.sub_self,max_eq_left (by decide : 0 ≤ 1),mul_one]
    push_cast
    have hp : (0:ℝ) < H := by positivity
    have kp : (0:ℝ) < K := by positivity
    apply le_of_eq
    field_simp
  · unfold weight
    apply sum_le_sum
    intro t a
    have lt := (mem_Ico.mp (valid a)).2
    unfold L
    rw [max_eq_right (by omega : 1 ≤ n-t)]
    push_cast
    have hp : (0:ℝ) < H := by positivity
    have tp : (0:ℝ) < ((n-t:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt lt
    have kp : (0:ℝ) < K := by positivity
    apply le_of_eq
    field_simp

/-- A mark is counted if it belongs to A or if a large shared prime
links it to an earlier member of A or the endpoint. Including the
endpoint in this upper bound is valid even for the unanchored scan. -/
def Paid (n H : ℕ) (A : Finset ℕ) (m : ℕ) : Prop :=
  m ∈ A ∨ 0 < m ∧ Shared 1 n H A m

/-- Using the actual rows saves one height factor. Neither greediness
nor pairwise coprimality is required of the paying set. -/
theorem paid_weight {n H : ℕ} (hn : 0 < n) (h : 0 < H) (height : n ≤ 2^H)
    {A U : Finset ℕ} (valid : A ⊆ Ico 1 n)
    (ok : ∀ m ∈ U, Paid n H A m) :
    weight n U ≤ 2 * weight n A + 1 := by
  classical
  have bill : (1:ℝ) * weight n (U \ A) ≤ 1 + weight n A := by
    have sh : ∀ m ∈ U \ A, Shared 1 n H A m := by
      intro m a
      obtain ⟨u,v⟩ := mem_sdiff.mp a
      exact (Or.resolve_left (ok m u) v).2
    simpa only [Nat.cast_one] using shared_cost (by decide : 0 < 1) hn h height valid sh
  have sub : weight n (U ∩ A) ≤ weight n A := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intros; positivity
  have eq : weight n (U \ A) + weight n (U ∩ A) = weight n U := by
    unfold weight
    have diff : U \ A = U \ (U ∩ A) := by ext; simp
    rw [diff]
    exact sum_sdiff inter_subset_left
  linarith only [bill,sub,eq]

/-- Exact pointwise criterion using a test family that may include
rejected marks and early collisions. -/
theorem paid_iff (b : Bool) (F : ℕ → Finset ℕ → Finset ℕ)
    (valid : ∀ n A, Greedy b n A → F n A ⊆ Ico 1 n) :
    ProblemSpec.Diverges b (fun n A => weight n (F n A)) ↔
      ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, ∀ A, Greedy b n A →
        ∃ H : ℕ, 0 < H ∧ n ≤ 2^H ∧ ∃ U : Finset ℕ, C < weight n U ∧
          ∀ m ∈ U, Paid n H (F n A) m := by
  constructor
  · intro yes C
    obtain ⟨K,hK⟩ := yes C
    refine ⟨K+1,?_⟩
    intro n hn A G
    exact ⟨n,by omega,Nat.lt_two_pow_self.le,F n A,hK n (by omega) A G,
      fun _ a => Or.inl a⟩
  · intro yes C
    obtain ⟨K,hK⟩ := yes (2*C+1)
    refine ⟨K+1,?_⟩
    intro n hn A G
    obtain ⟨H,h,e,U,w,ok⟩ := hK n (by omega) A G
    have bound := paid_weight (by omega : 0 < n) h e (valid n A G) ok
    change C < weight n (F n A)
    linarith only [w,bound]

theorem close_of_paid_rough
    (supply : ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, ∃ H : ℕ, 0 < H ∧ n ≤ 2^H ∧
      ∃ U : Finset ℕ, C < weight n U ∧ ∀ m ∈ U, Paid n H (roughSet n) m)
    (b : Bool) : ProblemSpec.RoughDiverges b ∧ ProblemSpec.FullDiverges b := by
  classical
  have yes : ProblemSpec.RoughDiverges b := by
    have sub : ∀ n A, Greedy b n A → roughSet n ⊆ Ico 1 n := by
      intro n A _ m a
      exact (mem_filter.mp a).1
    apply (paid_iff b (fun n _ => roughSet n) sub).mpr
    intro C
    obtain ⟨K,hK⟩ := supply C
    exact ⟨K,fun n hn _ _ => hK n hn⟩
  exact ⟨yes,ProblemSpec.full_yes_of_rough_yes b yes⟩

/-- A single sum over all links absorbs arbitrary depth. In particular
the reciprocal mass of the roots is at least (weight n U - 1)/2. -/
theorem forest_bound {n H : ℕ} (hn : 0 < n) (h : 0 < H) (height : n ≤ 2^H)
    {U roots : Finset ℕ} (valid : U ⊆ Ico 1 n)
    (ok : ∀ m ∈ U, m ∈ roots ∨ Shared 2 n H U m) :
    weight n U ≤ 2 * weight n roots + 1 := by
  have links : 2 * weight n (U \ roots) ≤ 1 + weight n U := by
    have sh : ∀ m ∈ U \ roots, Shared 2 n H U m := by
      intro m a
      obtain ⟨u,v⟩ := mem_sdiff.mp a
      exact (ok m u).resolve_left v
    simpa only [Nat.cast_ofNat] using shared_cost (by decide : 0 < 2) hn h height valid sh
  have sub : weight n (U ∩ roots) ≤ weight n roots := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intros; positivity
  have eq : weight n (U \ roots) + weight n (U ∩ roots) = weight n U := by
    unfold weight
    have diff : U \ roots = U \ (U ∩ roots) := by ext; simp
    rw [diff]
    exact sum_sdiff inter_subset_left
  linarith only [links,sub,eq]

theorem close_of_forest
    (supply : ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, ∃ H : ℕ, 0 < H ∧ n ≤ 2^H ∧
      ∃ U : Finset ℕ, U ⊆ Ico 1 n ∧ C < weight n U ∧
        ∀ m ∈ U, Rough m (n-m) ∨ Shared 2 n H U m)
    (b : Bool) : ProblemSpec.RoughDiverges b ∧ ProblemSpec.FullDiverges b := by
  classical
  have yes : ProblemSpec.RoughDiverges b := by
    intro C
    obtain ⟨K,hK⟩ := supply (2*C+1)
    refine ⟨K+1,?_⟩
    intro n hn A G
    obtain ⟨H,h,height,U,valid,w,ok⟩ := hK n (by omega)
    have bound : weight n U ≤ 2 * weight n (roughSet n) + 1 := by
      apply forest_bound (by omega : 0 < n) h height valid
      intro m a
      exact (ok m a).imp_left fun r => mem_filter.mpr ⟨valid a,r⟩
    change C < weight n (roughSet n)
    linarith only [w,bound]
  exact ⟨yes,ProblemSpec.full_yes_of_rough_yes b yes⟩


/-- Each edge pays only for its own quotient range. A prime p receives
floor(log₂ p) bits out of the parent's H-bit divisor budget. -/
def LocalLink (n H : ℕ) (U : Finset ℕ) (m : ℕ) : Prop :=
  ∃ t ∈ insert n U, m < t ∧ ∃ p J : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ t ∧
    (n-m)/p ≤ 2^J ∧ 2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 p * p

theorem local_row {n t H : ℕ} (ht : 0 < t) (tn : t ≤ n) (height : t ≤ 2^H)
    (h : 0 < H) (S : Finset ℕ) (P : ℕ → ℕ)
    (ok : ∀ m ∈ S, m < t ∧ (P m).Prime ∧ P m ∣ m ∧ P m ∣ t ∧
      ∃ J : ℕ, (n-m)/P m ≤ 2^J ∧
        2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 (P m) * P m) :
    2 * weight n S ≤ 1 / ((max 1 (n-t) : ℕ) : ℝ) := by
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
  have bound : 2 * (B:ℝ) * H * weight n S ≤ H := by
    have maps : ∀ m ∈ S, P m ∈ S.image P := fun _ a => mem_image_of_mem P a
    unfold weight
    rw [← sum_fiberwise_of_maps_to maps, mul_sum]
    apply le_trans _ (Nat.cast_le.mpr bits : ((∑ p ∈ S.image P, Nat.log 2 p : ℕ) : ℝ) ≤ H)
    rw [Nat.cast_sum]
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
    have bill : weight n F ≤ ((J:ℝ)+1)/p := by
      apply progression_cost hp
      intro m b
      obtain ⟨s,e⟩ := mem_filter.mp b
      obtain ⟨lt,_,d,u,_⟩ := ok m s
      rw [e] at d u
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub u d)
      exact ⟨by omega,d,by omega,(big m b).trans j⟩
    apply le_trans (mul_le_mul_of_nonneg_left bill (by positivity : (0:ℝ) ≤ 2 * B * H))
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < p)]
    unfold B
    exact_mod_cast cost
  change 2 * weight n S ≤ 1 / (B:ℝ)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < B)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < H)
  linarith only [bound]

theorem local_cost {n H : ℕ} (hn : 0 < n) (h : 0 < H) (height : n ≤ 2^H)
    {A S : Finset ℕ} (valid : A ⊆ Ico 1 n)
    (ok : ∀ m ∈ S, LocalLink n H A m) :
    2 * weight n S ≤ 1 + weight n A := by
  classical
  have ex : ∀ m ∈ S, ∃ t p : ℕ, t ∈ insert n A ∧ m < t ∧
      p.Prime ∧ p ∣ m ∧ p ∣ t ∧ ∃ J : ℕ, (n-m)/p ≤ 2^J ∧
        2 * max 1 (n-t) * H * (J+1) ≤ Nat.log 2 p * p := by
    intro m a
    obtain ⟨t,b,l,p,J,c,d,e,f,g⟩ := ok m a
    exact ⟨t,p,b,l,c,d,e,J,f,g⟩
  choose! T P spec using ex
  have maps : ∀ m ∈ S, T m ∈ insert n A := fun m a => (spec m a).1
  calc
    _ ≤ ∑ t ∈ insert n A, 1 / ((max 1 (n-t) : ℕ) : ℝ) := by
      unfold weight
      rw [← sum_fiberwise_of_maps_to maps, mul_sum]
      apply sum_le_sum
      intro t a
      have sz : 0 < t ∧ t ≤ n := by
        rcases mem_insert.mp a with e|u
        · omega
        · have := mem_Ico.mp (valid u)
          omega
      apply local_row sz.1 sz.2 (sz.2.trans height) h _ P
      intro m b
      obtain ⟨u,e⟩ := mem_filter.mp b
      rw [← e]
      exact (spec m u).2
    _ = _ := by
      have ne : n ∉ A := fun a => (lt_irrefl n) (mem_Ico.mp (valid a)).2
      rw [sum_insert ne, Nat.sub_self, max_eq_left (by decide : 0 ≤ 1), Nat.cast_one, div_one]
      congr 1
      unfold weight
      apply sum_congr rfl
      intro t a
      have := (mem_Ico.mp (valid a)).2
      rw [max_eq_right (by omega : 1 ≤ n-t)]

theorem local_forest_bound {n H : ℕ} (hn : 0 < n) (h : 0 < H) (height : n ≤ 2^H)
    {U roots : Finset ℕ} (valid : U ⊆ Ico 1 n)
    (ok : ∀ m ∈ U, m ∈ roots ∨ LocalLink n H U m) :
    weight n U ≤ 2 * weight n roots + 1 := by
  have links : 2 * weight n (U \ roots) ≤ 1 + weight n U := by
    have sh : ∀ m ∈ U \ roots, LocalLink n H U m := by
      intro m a
      obtain ⟨u,v⟩ := mem_sdiff.mp a
      exact (ok m u).resolve_left v
    exact local_cost hn h height valid sh
  have sub : weight n (U ∩ roots) ≤ weight n roots := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intros; positivity
  have eq : weight n (U \ roots) + weight n (U ∩ roots) = weight n U := by
    unfold weight
    have diff : U \ roots = U \ (U ∩ roots) := by ext; simp
    rw [diff]
    exact sum_sdiff inter_subset_left
  linarith only [links,sub,eq]

theorem close_of_local_forest
    (supply : ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, ∃ H : ℕ, 0 < H ∧ n ≤ 2^H ∧
      ∃ U : Finset ℕ, U ⊆ Ico 1 n ∧ C < weight n U ∧
        ∀ m ∈ U, Rough m (n-m) ∨ LocalLink n H U m)
    (b : Bool) : ProblemSpec.RoughDiverges b ∧ ProblemSpec.FullDiverges b := by
  classical
  have yes : ProblemSpec.RoughDiverges b := by
    intro C
    obtain ⟨K,hK⟩ := supply (2*C+1)
    refine ⟨K+1,?_⟩
    intro n hn A G
    obtain ⟨H,h,height,U,valid,w,ok⟩ := hK n (by omega)
    have bound : weight n U ≤ 2 * weight n (roughSet n) + 1 := by
      apply local_forest_bound (by omega : 0 < n) h height valid
      intro m a
      exact (ok m a).imp_left fun r => mem_filter.mpr ⟨valid a,r⟩
    change C < weight n (roughSet n)
    linarith only [w,bound]
  exact ⟨yes,ProblemSpec.full_yes_of_rough_yes b yes⟩

/-- With n=203, the only possible common prime is 101, below 144.
The parent 202 is rough at distance one and the child is not rough. -/
example : LocalLink 203 8 {202} 101 ∧ ¬ Shared 2 203 8 {202} 101 := by
  constructor
  · exact ⟨202, by simp, by decide, 101, 0, by decide, by decide, by decide,
      by decide, by decide⟩
  · rintro ⟨t,ht,_,p,_,d,_,c⟩
    have := Nat.le_of_dvd (by decide : 0 < 101) d
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl|rfl <;> norm_num at c <;> omega

end Erdos460.IntermediateLoss
#print axioms Erdos460.IntermediateLoss.center_blocks
#print axioms Erdos460.IntermediateLoss.masked_loss
#print axioms Erdos460.IntermediateLoss.exact_loss
#print axioms Erdos460.IntermediateLoss.intermediate
#print axioms Erdos460.IntermediateLoss.total_loss
#print axioms Erdos460.IntermediateLoss.close_of_surplus

#print axioms Erdos460.IntermediateLoss.strip_cost
#print axioms Erdos460.IntermediateLoss.close_of_interior
#print axioms Erdos460.IntermediateLoss.progression_cost
#print axioms Erdos460.IntermediateLoss.witness_cost
#print axioms Erdos460.IntermediateLoss.early_cost
#print axioms Erdos460.IntermediateLoss.early_of_remainder
#print axioms Erdos460.IntermediateLoss.close_of_early
#print axioms Erdos460.IntermediateLoss.paid_weight
#print axioms Erdos460.IntermediateLoss.paid_iff
#print axioms Erdos460.IntermediateLoss.close_of_paid_rough
#print axioms Erdos460.IntermediateLoss.shared_cost
#print axioms Erdos460.IntermediateLoss.forest_bound
#print axioms Erdos460.IntermediateLoss.close_of_forest
#print axioms Erdos460.IntermediateLoss.local_row
#print axioms Erdos460.IntermediateLoss.local_cost
#print axioms Erdos460.IntermediateLoss.local_forest_bound
#print axioms Erdos460.IntermediateLoss.close_of_local_forest
