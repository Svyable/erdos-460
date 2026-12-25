import research.IntermediateLoss
import ErdosAverageCertificates.Analytic.RoughAsymptotic

open Finset
namespace Erdos460.IntermediateLoss

/-- Strengthen the row count by the number of bits in its smallest eligible prime. -/
theorem bit_cost {n H J : ℕ} (S rows : Finset ℕ)
    (P row V L D : ℕ → ℕ)
    (size : ∀ i ∈ rows, 0 < V i ∧ V i ≤ 2^H ∧ 0 < L i ∧ 0 < D i)
    (ok : ∀ m ∈ S, row m ∈ rows ∧ m < n ∧ (P m).Prime ∧ P m ∣ m ∧
      P m ≤ n-m ∧ (n-m)/P m ≤ 2^J ∧ P m ∣ V (row m) ∧ L (row m) ≤ P m ∧ 2^D (row m) ≤ P m) :
    weight n S ≤ ∑ i ∈ rows, (H:ℝ)*((J:ℝ)+1)/L i / D i := by
  have maps : ∀ m ∈ S, row m ∈ rows := fun m a => (ok m a).1
  unfold weight
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_le_sum
  intro i hi
  let T := S.filter fun m => row m = i
  obtain ⟨pos,height,lo,dp⟩ := size i hi
  have rule : ∀ m ∈ T, m < n ∧ (P m).Prime ∧ P m ∣ m ∧ P m ≤ n-m ∧
      (n-m)/P m ≤ 2^J ∧ P m ∣ V i ∧ L i ≤ P m ∧ 2^D i ≤ P m := by
    intro m a
    obtain ⟨b,e⟩ := mem_filter.mp a
    rw [← e]
    exact (ok m b).2
  have pr : ∀ p ∈ T.image P, p.Prime ∧ p ∣ V i ∧ L i ≤ p ∧ 2^D i ≤ p := by
    intro p a
    obtain ⟨m,b,rfl⟩ := mem_image.mp a
    obtain ⟨_,u,_,_,_,v,w⟩ := rule m b
    exact ⟨u,v,w⟩
  have count : D i * (T.image P).card ≤ H := by
    have dvd : (∏ p ∈ T.image P, p) ∣ V i :=
      prod_primes_dvd _ (fun p b => (pr p b).1.prime) (fun p b => (pr p b).2.1)
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ = ∏ _p ∈ T.image P, (2:ℕ)^D i := by rw [prod_const,pow_mul]
      _ ≤ ∏ p ∈ T.image P, p := prod_le_prod (fun p b => (pr p b).2.2.2)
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
        (by exact_mod_cast lo : (0:ℝ) < L i) (by exact_mod_cast (pr p a).2.2.1 : (L i:ℝ) ≤ p))
      apply progression_cost (pr p a).1.pos
      intro m b
      obtain ⟨u,e⟩ := mem_filter.mp b
      obtain ⟨lt,_,d,l,r,_⟩ := rule m u
      rw [← e]
      exact ⟨lt,d,l,r⟩
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,le_div_iff₀ (by positivity),mul_div_assoc]
      have c : (D i:ℝ) * (T.image P).card ≤ H := by exact_mod_cast count
      calc
        _ = ((D i:ℝ) * (T.image P).card) * (((J:ℝ)+1)/L i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right c (by positivity)

noncomputable def fee (L d : ℕ) : ℝ :=
  1 / (d:ℝ) / ((L:ℝ) + Nat.log 2 d)

noncomputable def bill (n L : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ m ∈ A, fee L (n-m)

private theorem fee_le {L d : ℕ} (l : 0 < L) (pos : 0 < d) :
    fee L d ≤ 1 / (d:ℝ) / L := by
  unfold fee
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by simp)

open ErdosAverageCertificates in
private theorem shell_bound :
    ∃ (B Y : ℕ) (C : ℝ), 2 ≤ B ∧ 0 < Y ∧ 0 < C ∧
      ∀ n L j : ℕ, 0 < L → Y ≤ j → ∀ A : Finset ℕ, Admissible n A →
      (∀ m ∈ A, B^j ≤ n-m ∧ n-m < B^(j+1)) →
      bill n L A ≤ C / j - C / ((j:ℝ)+1) := by
  classical
  let c := Real.exp (-Real.eulerMascheroniConstant) + 1
  have cp : 0 < c := by unfold c; positivity
  obtain ⟨u,y,est⟩ := translatedRoughAsymptotic 1 (by norm_num)
  let B := 2^u + 4
  have four : 4 ≤ B := Nat.le_add_left _ _
  have hb : 2 ≤ B := by omega
  have logp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B,y+1,(c+Real.log 2)*B / Real.log 2,hb,by omega,by positivity,?_⟩
  intro n L j l yj A adm rule
  have jp : 0 < j := by omega
  have byj : 2^j ≤ B^j := Nat.pow_le_pow_left hb j
  have sz : (2^j)^u ≤ B^(j+1) := by
    rw [pow_right_comm]
    exact (Nat.pow_le_pow_left (show 2^u ≤ B from Nat.le_add_right _ _) j).trans
      (Nat.pow_le_pow_right (by omega : 0 < B) (by omega))
  let start : ℤ := (n:ℤ) - (B^(j+1):ℕ)
  have ys : y ≤ 2^j := by have aux : j < 2^j := Nat.lt_two_pow_self; omega
  let G := A.filter fun m => Rough m (2^j)
  have good : (G.card:ℝ) ≤ c * ((B^(j+1):ℕ):ℝ) / Real.log ((2^j:ℕ):ℝ) := by
    apply le_trans _ (est start (B^(j+1)) (2^j) ys sz).2
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun m : ℕ => (m:ℤ))
    · intro m a
      obtain ⟨r,w⟩ := mem_filter.mp a
      obtain ⟨lo,hi⟩ := rule m r
      have lt := (mem_Ico.mp (adm.1 r)).2
      change (m:ℤ) ∈ directLongSiftedInterval start (B^(j+1)) (primesUpTo (2^j)) zeroForbiddenResidues
      apply mem_directLongSiftedInterval.mpr
      refine ⟨by unfold start; omega,by unfold start; omega,?_⟩
      apply isRough_iff_avoidsZeroForbidden.mp
      exact w
    · intro i _ k _ e
      exact Int.ofNat_inj.mp e
  have bad : (A \ G).card ≤ 2^j := by
    have sm : ∀ m ∈ A \ G, m ∈ A ∧ m.minFac.Prime ∧ m.minFac ≤ 2^j := by
      intro m a
      obtain ⟨u,v⟩ := mem_sdiff.mp a
      have no : ¬ Rough m (2^j) := fun r => v (mem_filter.mpr ⟨u,r⟩)
      have ne : m ≠ 1 := fun e => no (Or.inl e)
      refine ⟨u,Nat.minFac_prime ne,?_⟩
      by_contra! lt
      exact no (Or.inr fun p pr d => lt.trans_le (Nat.minFac_le_of_dvd pr.two_le d))
    apply le_trans _ (show (Ioc 0 (2^j : ℕ)).card ≤ 2^j by simp)
    apply card_le_card_of_injOn Nat.minFac
    · intro m a
      exact mem_Ioc.mpr ⟨(sm m a).2.1.pos,(sm m a).2.2⟩
    · intro i a k b e
      by_contra ne
      have cop := adm.2 (sm i a).1 (sm k b).1 ne
      exact Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨i.minFac,(sm i a).2.1,Nat.minFac_dvd i,by rw [e]; exact Nat.minFac_dvd k⟩ cop
  have cap : (A.card:ℝ) ≤ (c + Real.log 2) * ((B^(j+1):ℕ):ℝ) / Real.log ((2^j:ℕ):ℝ) := by
    have pow : 2^j * j ≤ B^(j+1) := by
      calc
        _ ≤ 2^j * 2^j := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = (2*2)^j := (mul_pow _ _ _).symm
        _ ≤ B^(j+1) := (Nat.pow_le_pow_left (show 2*2 ≤ B from four) j).trans
          (Nat.pow_le_pow_right (by omega : 0 < B) (by omega))
    have err : ((2^j:ℕ):ℝ) ≤ Real.log 2 * ((B^(j+1):ℕ):ℝ) / Real.log ((2^j:ℕ):ℝ) := by
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,le_div_iff₀ (by positivity)]
      rw [← mul_assoc,mul_comm (Real.log 2)]
      apply mul_le_mul_of_nonneg_right _ logp.le
      exact_mod_cast pow
    have ca : A.card = (A \ G).card + G.card :=
      (card_sdiff_add_card_eq_card (show G ⊆ A from filter_subset _ _)).symm
    rw [ca,Nat.cast_add,add_mul,add_div,add_comm (((A \ G).card:ℝ))]
    exact add_le_add good ((Nat.cast_le.mpr bad).trans err)
  have bp : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  calc
    _ ≤ ∑ _m ∈ A, 1 / ((B^j:ℕ):ℝ) / ((j:ℝ)+1) := by
      apply sum_le_sum
      intro m a
      have lo := (rule m a).1
      have z := Nat.le_log_of_pow_le (by decide : 1 < 2) (byj.trans lo)
      unfold fee
      apply le_trans (div_le_div_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity : (0:ℝ) < ((B^j:ℕ):ℝ))
          (by exact_mod_cast lo : ((B^j:ℕ):ℝ) ≤ ((n-m:ℕ):ℝ))) (by positivity))
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast (show j+1 ≤ L + Nat.log 2 (n-m) by omega)
    _ ≤ ((c + Real.log 2) * ((B^(j+1):ℕ):ℝ) / Real.log ((2^j:ℕ):ℝ)) *
        (1 / ((B^j:ℕ):ℝ) / ((j:ℝ)+1)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right cap (by positivity)
    _ = _ := by
      push_cast
      rw [Real.log_pow,pow_succ]
      field_simp
      <;> ring

/-- Every pairwise coprime set has uniformly vanishing bill as the minimum
bit contribution L increases. The endpoint is arbitrary. -/
theorem admissible_bill_small (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℕ, ∀ L ≥ M, ∀ n : ℕ, ∀ A : Finset ℕ, Admissible n A → bill n L A < ε := by
  classical
  obtain ⟨B,Y,C,hb,hy,hc,shell⟩ := shell_bound
  obtain ⟨a,ha⟩ := exists_nat_gt (C / (ε/2))
  let T := a+Y
  have tp : 0 < T := by unfold T; omega
  have tail : C / T < ε/2 := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    apply (div_lt_iff₀ (by positivity : 0 < ε/2)).mp
    exact ha.trans_le (Nat.cast_le.mpr (by unfold T; omega))
  obtain ⟨M,hM⟩ := exists_nat_gt (((B^T:ℕ):ℝ) / (ε/2))
  refine ⟨M+1,?_⟩
  intro L hl n A adm
  have l : 0 < L := by omega
  have small : ((B^T:ℕ):ℝ) / L < ε/2 := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    apply (div_lt_iff₀ (by positivity : 0 < ε/2)).mp
    exact hM.trans_le (Nat.cast_le.mpr (by omega))
  let F := fun k : ℕ => A.filter fun m => n-m < B^k
  have bound (k : ℕ) (hk : T ≤ k) :
      bill n L (F k) + C / k ≤ ((B^T:ℕ):ℝ) / L + C / T := by
    induction k, hk using Nat.le_induction with
    | base =>
      have dom : ∀ m ∈ F T, m < n ∧ n-m < B^T := by
        intro m u
        obtain ⟨r,v⟩ := mem_filter.mp u
        exact ⟨(mem_Ico.mp (adm.1 r)).2,v⟩
      have count : (F T).card ≤ B^T := by
        rw [← card_range (B^T)]
        apply card_le_card_of_injOn (fun m => n-m)
        · intro m u
          exact mem_range.mpr (dom m u).2
        · intro i u j v e
          change n-i = n-j at e
          have := (dom i u).1
          have := (dom j v).1
          omega
      apply add_le_add_left
      calc
        _ ≤ ∑ _m ∈ F T, (1:ℝ)/L := by
          apply sum_le_sum
          intro m u
          have z := Nat.sub_pos_of_lt (dom m u).1
          apply le_trans (fee_le l z)
          apply div_le_div_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ (by positivity),one_mul]
          exact_mod_cast (show 1 ≤ n-m by omega)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,mul_one_div]
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (by positivity)
    | succ k hk ih =>
      have sub : F k ⊆ F (k+1) := by
        intro m u
        obtain ⟨r,v⟩ := mem_filter.mp u
        exact mem_filter.mpr ⟨r,v.trans_le (Nat.pow_le_pow_right (by omega) (by omega))⟩
      have pair : Admissible n (F (k+1) \ F k) := by
        have subA : F (k+1) \ F k ⊆ A := fun _ a => (mem_filter.mp (mem_sdiff.mp a).1).1
        exact ⟨by intro _ u; exact adm.1 (subA u),by intro _ a _ b ne; exact adm.2 (subA a) (subA b) ne⟩
      have step := shell n L k l (by unfold T at hk; omega) (F (k+1) \ F k) pair (by
        intro m u
        obtain ⟨v,w⟩ := mem_sdiff.mp u
        obtain ⟨r,hi⟩ := mem_filter.mp v
        exact ⟨le_of_not_gt fun lt => w (mem_filter.mpr ⟨r,lt⟩),hi⟩)
      have eq : bill n L (F (k+1) \ F k) + bill n L (F k) = bill n L (F (k+1)) :=
        sum_sdiff sub
      rw [Nat.cast_succ]
      linarith only [eq,step,ih]
  have all : F (T+n) = A := by
    apply filter_eq_self.mpr
    intro m _
    have ht : T+n < 2^(T+n) := Nat.lt_two_pow_self
    have := ht.trans_le (Nat.pow_le_pow_left hb (T+n))
    omega
  have fin := bound (T+n) (by omega)
  rw [all] at fin
  have nn : (0:ℝ) ≤ C / ((T+n:ℕ):ℝ) := by positivity
  linarith only [fin,small,tail,nn]

/-- The endpoint contributes 1/L. Every other parent pays its reciprocal
age divided by L plus the binary logarithm of its age. -/
theorem shared_bill {K n H L : ℕ} (hk : 0 < K) (hn : 0 < n)
    (l : 0 < L) (lh : 2^L ≤ H) (height : n ≤ 2^H)
    {A S : Finset ℕ} (valid : A ⊆ Ico 1 n)
    (ok : ∀ m ∈ S, Shared K n H A m) :
    weight n S ≤ 1 / (L:ℝ) + bill n L A := by
  classical
  have h : 0 < H := lt_of_lt_of_le (by positivity) lh
  let W := fun t : ℕ => H*(H+1)*max 1 (n-t)
  let D := fun t : ℕ => L + Nat.log 2 (max 1 (n-t))
  have sz : ∀ t ∈ insert n A, 0 < t ∧ t ≤ n := by
    intro t a
    rcases mem_insert.mp a with e|u
    · omega
    · have := mem_Ico.mp (valid u)
      omega
  have ex : ∀ m ∈ S, ∃ t p : ℕ, t ∈ insert n A ∧ m < t ∧
      p.Prime ∧ p ∣ m ∧ p ∣ t ∧ W t ≤ p := by
    intro m a
    obtain ⟨t,b,u,p,c,d,e,f⟩ := ok m a
    have v : 1 * W t ≤ K * W t := Nat.mul_le_mul_right _ hk
    rw [one_mul] at v
    exact ⟨t,p,b,u,c,d,e,v.trans f⟩
  choose! T P spec using ex
  have cost : weight n S ≤ ∑ t ∈ insert n A, (H:ℝ)*((H:ℝ)+1)/W t / D t := by
    apply bit_cost (H := H) (J := H) S (insert n A) P T id W D
    · intro t a
      obtain ⟨u,v⟩ := sz t a
      exact ⟨u,v.trans height,by unfold W; positivity,by unfold D; positivity⟩
    · intro m a
      obtain ⟨b,u,pr,d,e,f⟩ := spec m a
      have hi := (sz _ b).2
      have pd := Nat.le_of_dvd (Nat.sub_pos_of_lt u) (Nat.dvd_sub e d)
      refine ⟨b,by omega,pr,d,by omega,
        (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans height),e,f,?_⟩
      apply le_trans _ f
      unfold D W
      rw [pow_add]
      apply Nat.mul_le_mul
      · exact lh.trans (by rw [mul_add,mul_one]; omega)
      · exact Nat.pow_log_le_self 2 (by omega)
  apply cost.trans
  have ne : n ∉ A := fun a => (lt_irrefl n) (mem_Ico.mp (valid a)).2
  rw [sum_insert ne]
  apply add_le_add
  · unfold W D
    rw [Nat.sub_self,max_eq_left (by decide : 0 ≤ 1),mul_one,Nat.log_one_right,add_zero]
    push_cast
    have hp : (0:ℝ) < H := by positivity
    rw [div_self (by positivity)]
  · unfold bill
    apply sum_le_sum
    intro t a
    have lt := (mem_Ico.mp (valid a)).2
    unfold W D fee
    rw [max_eq_right (by omega : 1 ≤ n-t)]
    push_cast
    have hp : (0:ℝ) < H := by positivity
    have tp : (0:ℝ) < ((n-t:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt lt
    apply le_of_eq
    field_simp

/-- Uniform absolute vanishing. The set may vary with n, and its
nonroot members may themselves pay for other nonroot members. -/
theorem forest_vanishing (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ H K : ℕ, n ≤ 2^H → 0 < K →
      ∀ A U : Finset ℕ, Admissible n A → U ⊆ Ico 1 n →
        (∀ m ∈ U, m ∈ A ∨ Shared K n H U m) →
        weight n (U \ A) < ε := by
  classical
  obtain ⟨M,small⟩ := admissible_bill_small (ε/4) (by positivity)
  obtain ⟨a,ha⟩ := exists_nat_gt (1 / (ε/4))
  let L := M + a + 2
  have l : 0 < L := by unfold L; omega
  have two : (2:ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by unfold L; omega)
  have anchor : 1 / (L:ℝ) < ε/4 := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    apply (div_lt_iff₀ (by positivity : 0 < ε/4)).mp
    exact ha.trans_le (Nat.cast_le.mpr (by unfold L; omega))
  refine ⟨2^(2^L),?_⟩
  intro n hn H K height hk A U adm valid ok
  have pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have lh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hn.trans height)
  let S := U \ A
  have paid : weight n S ≤ 1 / (L:ℝ) + bill n L U := by
    apply shared_bill hk pos l lh height valid
    intro m a
    obtain ⟨u,v⟩ := mem_sdiff.mp a
    exact (ok m u).resolve_left v
  have split : bill n L S + bill n L (U ∩ A) = bill n L U := by
    unfold bill S
    have diff : U \ A = U \ (U ∩ A) := by ext; simp
    rw [diff]
    exact sum_sdiff inter_subset_left
  have roots : bill n L (U ∩ A) < ε/4 := by
    apply lt_of_le_of_lt _ (small L (by unfold L; omega) n A adm)
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intros; unfold fee; positivity
  have half : bill n L S ≤ weight n S / 2 := by
    unfold bill weight
    rw [sum_div]
    apply sum_le_sum
    intro m a
    have lt := (mem_Ico.mp (valid (mem_sdiff.mp a).1)).2
    exact (fee_le l (Nat.sub_pos_of_lt lt)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) two)
  change weight n S < ε
  linarith only [anchor,paid,split,roots,half]

/-- The rough-root specialization, independently of the scan convention. -/
theorem rough_forest_vanishing (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ H K : ℕ, n ≤ 2^H → 0 < K →
      ∀ U : Finset ℕ, U ⊆ Ico 1 n →
        (∀ m ∈ U, Rough m (n-m) ∨ Shared K n H U m) →
        weight n (U \ roughSet n) < ε := by
  classical
  obtain ⟨N,hN⟩ := forest_vanishing ε he
  refine ⟨N,?_⟩
  intro n hn H K height hk U valid ok
  obtain ⟨A,G⟩ := greedy_exists true n
  have sub := rough_forced G
  have good : Admissible n (roughSet n) := by
    constructor
    · intro m a
      exact G.1.1 (sub a)
    · intro i a j b ne
      exact G.1.2 (sub a) (sub b) ne
  apply hN n hn H K height hk (roughSet n) U good valid
  intro m a
  exact (ok m a).imp_left fun r => mem_filter.mpr ⟨valid a,r⟩

end Erdos460.IntermediateLoss
#print axioms Erdos460.IntermediateLoss.bit_cost
#print axioms Erdos460.IntermediateLoss.admissible_bill_small
#print axioms Erdos460.IntermediateLoss.shared_bill
#print axioms Erdos460.IntermediateLoss.forest_vanishing
#print axioms Erdos460.IntermediateLoss.rough_forest_vanishing
