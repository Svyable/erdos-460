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
      ∀ n L j : ℕ, 0 < L → Y ≤ j → ∀ A : Finset ℕ,
      (∀ m ∈ A, m ∈ Erdos460.roughSet n ∧ B^j ≤ n-m ∧ n-m < B^(j+1)) →
      bill n L A ≤ C / j - C / ((j:ℝ)+1) := by
  classical
  let c := Real.exp (-Real.eulerMascheroniConstant) + 1
  have cp : 0 < c := by unfold c; positivity
  obtain ⟨u,y,est⟩ := translatedRoughAsymptotic 1 (by norm_num)
  let B := 2^u + 2
  have hb : 2 ≤ B := by unfold B; omega
  have logp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B,y+1,c*B / Real.log 2,hb,by omega,by positivity,?_⟩
  intro n L j l yj A rule
  have jp : 0 < j := by omega
  have byj : 2^j ≤ B^j := Nat.pow_le_pow_left hb j
  have sz : (2^j)^u ≤ B^(j+1) := by
    rw [pow_right_comm]
    exact (Nat.pow_le_pow_left (show 2^u ≤ B by unfold B; omega) j).trans
      (Nat.pow_le_pow_right (by omega : 0 < B) (by omega))
  let start : ℤ := (n:ℤ) - (B^(j+1):ℕ)
  have ys : y ≤ 2^j := by have aux : j < 2^j := Nat.lt_two_pow_self; omega
  have cap : (A.card:ℝ) ≤ c * ((B^(j+1):ℕ):ℝ) / Real.log ((2^j:ℕ):ℝ) := by
    apply le_trans _ (est start (B^(j+1)) (2^j) ys sz).2
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun m : ℕ => (m:ℤ))
    · intro m a
      obtain ⟨r,lo,hi⟩ := rule m a
      obtain ⟨dom,w⟩ := mem_filter.mp r
      have lt := (mem_Ico.mp dom).2
      apply mem_directLongSiftedInterval.mpr
      refine ⟨by unfold start; omega,by unfold start; omega,?_⟩
      apply isRough_iff_avoidsZeroForbidden.mp
      rcases w with e|w
      · exact Or.inl e
      · exact Or.inr fun p pr dvd => lt_of_le_of_lt (byj.trans lo) (w p pr dvd)
    · intro i _ k _ e
      exact Int.ofNat_inj.mp e
  have bp : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  calc
    _ ≤ ∑ _m ∈ A, 1 / ((B^j:ℕ):ℝ) / ((j:ℝ)+1) := by
      apply sum_le_sum
      intro m a
      have lo := (rule m a).2.1
      have z := Nat.le_log_of_pow_le (by decide : 1 < 2) (byj.trans lo)
      unfold fee
      apply le_trans (div_le_div_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity : (0:ℝ) < ((B^j:ℕ):ℝ))
          (by exact_mod_cast lo : ((B^j:ℕ):ℝ) ≤ ((n-m:ℕ):ℝ))) (by positivity))
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast (show j+1 ≤ L + Nat.log 2 (n-m) by omega)
    _ ≤ (c * ((B^(j+1):ℕ):ℝ) / Real.log ((2^j:ℕ):ℝ)) *
        (1 / ((B^j:ℕ):ℝ) / ((j:ℝ)+1)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right cap (by positivity)
    _ = _ := by
      push_cast
      rw [Real.log_pow,pow_succ]
      field_simp
      <;> ring

/-- The whole rough set has uniformly vanishing bill as the minimum
bit contribution L increases. The endpoint is arbitrary. -/
theorem rough_bill_small (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℕ, ∀ L ≥ M, ∀ n : ℕ, bill n L (roughSet n) < ε := by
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
  intro L hl n
  have l : 0 < L := by omega
  have small : ((B^T:ℕ):ℝ) / L < ε/2 := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    apply (div_lt_iff₀ (by positivity : 0 < ε/2)).mp
    exact hM.trans_le (Nat.cast_le.mpr (by omega))
  let F := fun k : ℕ => (roughSet n).filter fun m => n-m < B^k
  have bound (k : ℕ) (hk : T ≤ k) :
      bill n L (F k) + C / k ≤ ((B^T:ℕ):ℝ) / L + C / T := by
    induction k, hk using Nat.le_induction with
    | base =>
      have dom : ∀ m ∈ F T, m < n ∧ n-m < B^T := by
        intro m u
        obtain ⟨r,v⟩ := mem_filter.mp u
        exact ⟨(mem_Ico.mp (mem_filter.mp r).1).2,v⟩
      have count : (F T).card ≤ B^T := by
        rw [← card_range (B^T)]
        apply card_le_card_of_injOn (fun m => n-m)
        · intro m u
          exact mem_range.mpr (dom m u).2
        · intro i u j v e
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
      have step := shell n L k l (by unfold T at hk; omega) (F (k+1) \ F k) (by
        intro m u
        obtain ⟨v,w⟩ := mem_sdiff.mp u
        obtain ⟨r,hi⟩ := mem_filter.mp v
        exact ⟨r,le_of_not_gt fun lt => w (mem_filter.mpr ⟨r,lt⟩),hi⟩)
      have eq : bill n L (F (k+1) \ F k) + bill n L (F k) = bill n L (F (k+1)) :=
        sum_sdiff sub
      rw [Nat.cast_succ]
      linarith only [eq,step,ih]
  have all : F (T+n) = roughSet n := by
    apply filter_eq_self.mpr
    intro m _
    have ht : T+n < 2^(T+n) := Nat.lt_two_pow_self
    have := ht.trans_le (Nat.pow_le_pow_left hb (T+n))
    omega
  have fin := bound (T+n) (by omega)
  rw [all] at fin
  have nn : (0:ℝ) ≤ C / ((T+n:ℕ):ℝ) := by positivity
  linarith only [fin,small,tail,nn]

end Erdos460.IntermediateLoss
#print axioms Erdos460.IntermediateLoss.bit_cost
#print axioms Erdos460.IntermediateLoss.rough_bill_small
