import research.SixReturns
import PrimeNumberTheoremAnd.IEANTN.Mertens

open Finset Filter
namespace Erdos460.SixReturns

private def ps (y : ℕ) := (Ioc 0 y).filter Nat.Prime

private theorem height {n s L : ℕ} (h : s < n) (hn : n < 2^(L+1))
    (V : Finset ℕ) (hv : ∀ p ∈ V, Nat.Prime p ∧ L < p ∧ p ∣ n-s) :
    mass 0 V ≤ 1 := by
  have d : (∏ p ∈ V, p) ∣ n-s :=
    prod_primes_dvd _ (fun p hp => (hv p hp).1.prime) (fun p hp => (hv p hp).2.2)
  have c : V.card < L+1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2^V.card = ∏ _p ∈ V, (2:ℕ) := by simp
      _ ≤ ∏ p ∈ V, p := prod_le_prod (fun p hp => (hv p hp).1.two_le)
      _ ≤ n-s := Nat.le_of_dvd (by omega) d
      _ < _ := by omega
  calc
    mass 0 V ≤ ∑ _p ∈ V, 1 / ((L:ℝ)+1) := by
      apply sum_le_sum
      intro p hp
      rw [zero_add]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hv p hp).2.1)
    _ ≤ 1 := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast (show V.card ≤ L+1 by omega)

private theorem supply {n s L D : ℕ} (h : s < n) (hn : n < 2^(L+1)) (hl : 4 ≤ L) :
    mass 0 (ps D) ≤ mass 0 (ps L) + 1 + mass 0 (sources n s D) := by
  classical
  let V := (ps D).filter fun p => L < p ∧ p ∣ n-s
  have cap := height h hn V (by
    intro p hp
    exact ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
  have mono : ∀ U W : Finset ℕ, mass 0 (U ∪ W) ≤ mass 0 U + mass 0 W := by
    intro U W
    have t : 0 ≤ mass 0 (U ∩ W) := by unfold mass; positivity
    have e : mass 0 (U ∪ W) + mass 0 (U ∩ W) = mass 0 U + mass 0 W :=
      by unfold mass; exact sum_union_inter
    linarith
  have sub : ps D ⊆ (ps L ∪ V) ∪ sources n s D := by
    intro p hp
    obtain ⟨b,pr⟩ := mem_filter.mp hp
    obtain ⟨lp,up⟩ := mem_Ioc.mp b
    by_cases t : p ≤ L
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lp,t⟩,pr⟩))
    by_cases d : p ∣ n-s
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,by omega,d⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,up⟩,pr,d⟩)
  have u : mass 0 (ps D) ≤ mass 0 ((ps L ∪ V) ∪ sources n s D) :=
    sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
  exact u.trans ((mono _ _).trans (add_le_add (by linarith [mono (ps L) V]) le_rfl))

private theorem prime_bound :
    ∃ B : ℝ, ∀ t : ℕ, 2 ≤ t → |mass 0 (ps t) - Real.log (Real.log t)| ≤ B := by
  obtain ⟨B,h⟩ := Mertens.sum_prime_div_eq_log_log
  refine ⟨B,fun t ht => ?_⟩
  have b := h (t:ℝ) (by exact_mod_cast ht)
  rw [Nat.floor_natCast] at b
  simpa only [mass,ps,zero_add] using b

/-- At every large endpoint a fixed power of log n already supplies
arbitrarily large reciprocal mass of primes missing from the even mark. -/
theorem source_growth (C : ℝ) :
    ∃ a N : ℕ, 0 < a ∧ ∀ n ≥ N, ∀ s : ℕ, s ≤ 1 →
      let D := (Nat.log 2 n)^a
      3 ≤ D ∧ s+D < n ∧ C < mass 0 (sources n s D) := by
  obtain ⟨B,hB⟩ := prime_bound
  obtain ⟨a,ha⟩ := exists_nat_gt (Real.exp (C+2*B+1))
  have ap : 0 < (a:ℝ) := (Real.exp_pos _).trans ha
  have ag : 0 < a := by exact_mod_cast ap
  have al := Real.log_lt_log (Real.exp_pos _) ha
  rw [Real.log_exp] at al
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt a (by norm_num : (1:ℝ) < 2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨K,hK⟩ := eventually_atTop.1 ev
  refine ⟨a,2^(K+4),ag,?_⟩
  intro n hn s hs
  let L := Nat.log 2 n
  have big : K+4 ≤ L := Nat.le_log_of_pow_le (by decide) hn
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  have dn : 2*L^a < n := by
    have t : (L:ℝ)^a / 2^L < 1/2 := hK L (by omega)
    have u := (div_lt_div_iff₀ (by positivity) (by norm_num)).mp t
    rw [one_mul,mul_comm] at u
    exact lt_of_lt_of_le (by exact_mod_cast u : 2*L^a < 2^L)
      (Nat.pow_log_le_self 2 np.ne')
  have ld : L ≤ L^a := Nat.le_self_pow ag.ne' _
  refine ⟨by change 3 ≤ L^a; omega,by change s+L^a < n; omega,?_⟩
  change C < mass 0 (sources n s (L^a))
  have u := supply (s := s) (D := L^a) (by omega : s < n)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) (by change 4 ≤ L; omega)
  have h1 := (abs_le.mp (hB L (by omega))).2
  have h2 := (abs_le.mp (hB (L^a) (by omega))).1
  rw [Nat.cast_pow,Real.log_pow,Real.log_mul ap.ne'
    (Real.log_pos (by exact_mod_cast (show 1 < L by omega) : (1:ℝ) < L)).ne'] at h2
  change mass 0 (ps (L^a)) ≤ mass 0 (ps L) + 1 + mass 0 (sources n s (L^a)) at u
  linarith

/-- No case distinction on primorials or on the number of exceptions.
The full weight and genuinely distant rejections cannot both stay bounded. -/
theorem unavoidable (C : ℝ) :
    ∃ a N : ℕ, 0 < a ∧ ∀ n ≥ N, ∀ A, Greedy true n A →
      ∃ s ≤ 1, 2 ∣ n-s ∧
      let D := (Nat.log 2 n)^a
      3 ≤ D ∧ s+D < n ∧
      C < weight n A + mass s (distant n s D A) := by
  obtain ⟨a,N,ha,large⟩ := source_growth (100*(C+102))
  refine ⟨a,N,ha,?_⟩
  intro n hn A G
  let s := n%2
  have hs : s ≤ 1 := by unfold s; omega
  obtain ⟨lo,hi,m⟩ := large n hn s hs
  refine ⟨s,hs,by unfold s; omega,lo,hi,?_⟩
  have := m.trans_le (ledger G hs lo hi)
  linarith

/-- At any endpoint where the rough contribution is bounded, the proper
contribution plus the distant rejections must supply the balance. -/
theorem rough_alternative (B C : ℝ) :
    ∃ a N : ℕ, 0 < a ∧ ∀ n ≥ N, ProblemSpec.forcedWeight n ≤ B →
      ∀ A, Greedy true n A →
      ∃ s ≤ 1, 2 ∣ n-s ∧
        C < properWeight n A + mass s (distant n s ((Nat.log 2 n)^a) A) := by
  obtain ⟨a,N,ha,h⟩ := unavoidable (B+C)
  refine ⟨a,N,ha,?_⟩
  intro n hn r A G
  obtain ⟨s,hs,ev,_,_,large⟩ := h n hn A G
  rw [ProblemSpec.full_split G] at large
  exact ⟨s,hs,ev,by linarith⟩

end Erdos460.SixReturns
#print axioms Erdos460.SixReturns.source_growth
#print axioms Erdos460.SixReturns.unavoidable
#print axioms Erdos460.SixReturns.rough_alternative
