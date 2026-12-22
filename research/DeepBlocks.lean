import ProblemSpec

namespace Erdos460.DeepBlocks
open ProblemSpec

/-- A row (T,p) denotes the translate T-p, expiring at T. -/
def Live (n : ℕ) (x : ℕ × ℕ) : Prop :=
  x.2 < x.1 ∧ x.1 - x.2 < n ∧ n < x.1 ∧ (x.1 - x.2).minFac = x.2

/-- Any finite collection of future expiry rows pays simultaneously.
No independence or restriction on the set of future times. -/
theorem cumulative (n : ℕ) (S : Finset (ℕ × ℕ)) (h : ∀ x ∈ S, Live n x) :
    (∑ x ∈ S, (1:ℝ) / ((n - (x.1 - x.2) : ℕ) : ℝ)) ≤ forcedWeight n := by
  classical
  let f := fun x : ℕ × ℕ => x.1 - x.2
  have hi : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    rintro ⟨t,p⟩ hx ⟨u,q⟩ hy he
    obtain ⟨ht,_,_,hp⟩ := h _ hx
    obtain ⟨hu,_,_,hq⟩ := h _ hy
    change t-p = u-q at he
    change (t-p).minFac = p at hp
    change (u-q).minFac = q at hq
    rw [he] at hp
    change p < t at ht
    change q < u at hu
    exact Prod.ext (show t=u by omega) (show p=q by omega)
  have hs : S.image f ⊆ roughSet n := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨ht,hn,hu,hp⟩ := h x hx
    unfold f
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,hn⟩, Or.inr ?_⟩
    intro q hq hd
    have := Nat.minFac_le_of_dvd hq.two_le hd
    omega
  have hb : weight n (S.image f) ≤ forcedWeight n :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  unfold weight at hb
  rw [Finset.sum_image hi] at hb
  exact hb

/-- Force the exact exponent k(p)+1 of each least prime p. -/
private theorem wheel (Y K : ℕ) (k : ℕ → ℕ) :
    ∃ A M : ℕ, K < A ∧ 0 < M ∧ ∀ j p : ℕ, p.Prime → p ≤ Y →
      A + M*j ≡ p + p^(k p+1) [MOD p^(k p+2)] := by
  let s := (Finset.range (Y+1)).filter Nat.Prime
  let g := fun p : ℕ => p^(k p+2)
  have hp : ∀ p ∈ s, Nat.Prime p := fun _ h => (Finset.mem_filter.mp h).2
  have hpos : ∀ p ∈ s, 0 < g p := fun p h => pow_pos (hp p h).pos _
  obtain ⟨m,hm⟩ := Nat.chineseRemainderOfFinset (fun p => p+p^(k p+1)) g s
    (fun i hi => (hpos i hi).ne') (fun {p} ha {q} hb hne =>
      (((Nat.coprime_primes (hp p ha) (hp q hb)).mpr hne).pow_left _).pow_right _)
  let M := ∏ p ∈ s, g p
  have hM : 0 < M := Finset.prod_pos hpos
  refine ⟨m + (K+1)*M, M, ?_, hM, ?_⟩
  · have := Nat.le_mul_of_pos_right (K+1) hM
    omega
  intro j p hpp hl
  have hs : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hpp⟩
  have dp : g p ∣ M := Finset.dvd_prod_of_mem g hs
  have h1 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dp (K+1))
  have h2 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dp j)
  simpa only [Nat.add_zero] using ((hm p hs).add h1).add h2

private theorem wheel_row {T Y p : ℕ} {k : ℕ → ℕ}
    (ht : Y+1 < T) (hw : ∀ q : ℕ, q.Prime → q ≤ Y →
      T ≡ q + q^(k q+1) [MOD q^(k q+2)]) (hp : p.Prime) (hl : p ≤ Y) :
    (T-p).minFac = p ∧ p^(k p+1) ∣ T-p ∧ ¬ p^(k p+2) ∣ T-p := by
  have hall : ∀ q : ℕ, q.Prime → q ≤ Y → q ∣ T := by
    intro q hq hle
    apply ((hw q hq hle).dvd_iff (dvd_pow_self q (by omega : k q+2 ≠ 0))).mpr
    exact dvd_add (dvd_refl _) (dvd_pow_self q (by omega))
  have hm := hw p hp hl
  have hx : p + (T-p) ≡ p + p^(k p+1) [MOD p^(k p+2)] := by
    rwa [Nat.add_sub_of_le (by omega : p ≤ T)]
  have hy := Nat.ModEq.add_left_cancel' p hx
  have hd : p ∣ T-p := Nat.dvd_sub (hall p hp hl) (dvd_refl _)
  refine ⟨?_, (hy.dvd_iff (pow_dvd_pow p (by omega : k p+1 ≤ k p+2))).mpr
    (dvd_refl _), ?_⟩
  · have hu := Nat.minFac_le_of_dvd hp.two_le hd
    have hq := Nat.minFac_prime (show T-p ≠ 1 by omega)
    have hd' := Nat.dvd_sub (hall _ hq (by omega)) (Nat.minFac_dvd (T-p))
    rw [show T-(T-p)=p by omega] at hd'
    exact ((hp.dvd_iff_eq hq.ne_one).mp hd').symm
  · intro h
    have he := Nat.le_of_dvd (pow_pos hp.pos _) ((hy.dvd_iff (dvd_refl _)).mp h)
    exact (not_le_of_gt (pow_lt_pow_right₀ hp.one_lt
      (show k p+1 < k p+2 by omega))) he

theorem supply (a : ℕ) (C : ℝ) :
    ∃ s : Finset ℕ, (∀ i ∈ s, Nat.Prime i ∧ a ≤ i) ∧ C < ∑ i ∈ s, (1:ℝ)/i := by
  classical
  by_contra hn
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c := C + ∑ i ∈ Finset.range a, (1:ℝ)/i)
  · intro n
    simp only [Set.indicator_apply]
    split <;> positivity
  intro n
  let s := (Finset.range n).filter Nat.Prime
  let t := s \ Finset.range a
  have ht : ∀ i ∈ t, Nat.Prime i ∧ a ≤ i := by
    intro i hi
    simp only [t,s,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_range,not_lt] at hi
    exact ⟨hi.1.2,hi.2⟩
  have hb : (∑ i ∈ t, (1:ℝ)/i) ≤ C := le_of_not_gt fun h => hn ⟨t,ht,h⟩
  calc
    _ = ∑ i ∈ s, (1:ℝ)/i := by simp [s, Set.indicator_apply, Finset.sum_filter]
    _ ≤ ∑ i ∈ t ∪ Finset.range a, (1:ℝ)/i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        by_cases he : i ∈ Finset.range a <;> simp [t, hi, he]
      · intros; positivity
    _ ≤ _ := by
      rw [Finset.sum_union (by exact Finset.sdiff_disjoint)]
      exact add_le_add_left hb _

/-- Arbitrarily large common mass on periodically repeated blocks, with a
prescribed valuation function and a lower cutoff on every contributing offset. -/
theorem deep_blocks (C : ℝ) (K L B : ℕ) (k : ℕ → ℕ) :
    ∃ A M : ℕ, K+L < A ∧ 0 < M ∧ ∀ j : ℕ, ∃ W : Finset ℕ,
      (∀ m ∈ W, let p := m.minFac
        p^(k p+1) ∣ m ∧ ¬ p^(k p+2) ∣ m) ∧
      ∀ n : ℕ, A+M*j ≤ n+L → n < A+M*j →
        (∀ m ∈ W, B < n-m) ∧ W ⊆ roughSet n ∧ C < weight n W ∧
        C < forcedWeight n ∧ ∀ b A', Greedy b n A' → W ⊆ A' ∧ C < weight n A' := by
  classical
  obtain ⟨s,hs,hmass⟩ := supply (B+L+2) C
  let Y := s.sup id
  obtain ⟨A,M,hA,hM,hw⟩ := wheel Y (K+L+Y+1) k
  refine ⟨A,M,by omega,hM,?_⟩
  intro j
  let T := A+M*j
  let f := fun p => T-p
  have ht : Y+1 < T := by unfold T; omega
  have hl : ∀ p ∈ s, p ≤ Y := fun p h => Finset.le_sup (f := id) h
  have row := fun p (h : p ∈ s) => wheel_row ht (hw j) (hs p h).1 (hl p h)
  refine ⟨s.image f, ?_, ?_⟩
  · intro m hm
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
    dsimp only [f]
    rw [(row p hp).1]
    exact (row p hp).2
  intro n hn hu
  change T ≤ n+L at hn
  change n < T at hu
  have bounds : ∀ p ∈ s, 0 < f p ∧ B < n-f p ∧ n-f p < p := by
    intro p hp
    have := (hs p hp).2
    have := hl p hp
    unfold f
    omega
  have hsub : s.image f ⊆ roughSet n := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨h1,h2,h3⟩ := bounds p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1,by omega⟩,Or.inr ?_⟩
    intro q hq hd
    exact h3.trans_le ((row p hp).1.symm.le.trans (Nat.minFac_le_of_dvd hq.two_le hd))
  have hi : Set.InjOn f (s : Set ℕ) := by
    intro p hp q hq he
    have := hl p hp
    have := hl q hq
    unfold f at he
    omega
  have hmass' : C < weight n (s.image f) := by
    unfold weight
    rw [Finset.sum_image hi]
    apply hmass.trans_le
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨_,h2,h3⟩ := bounds p hp
    exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < n-f p by omega))
      (by exact_mod_cast h3.le)
  have hf : C < forcedWeight n := hmass'.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  refine ⟨?_,hsub,hmass',hf,?_⟩
  · intro m hm
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
    exact (bounds p hp).2.1
  intro b A' hG
  refine ⟨hsub.trans (rough_forced hG),?_⟩
  rw [full_split hG]
  exact hf.trans_le (le_add_of_nonneg_right (weight_nonneg _ _))


/-- The tail past the whole modulus is independent of the actual distance
to the next endpoint in a prescribed progression. -/
noncomputable def past (t D : ℕ) : ℝ :=
  weight t ((roughSet t).filter fun m => D < t-m)

theorem past_le {n t D : ℕ} (h : n ≤ t) (hd : t ≤ n+D) :
    past t D ≤ forcedWeight n := by
  classical
  let S := (roughSet t).filter fun m => D < t-m
  have hs : ∀ m ∈ S, m < n ∧ m ∈ roughSet n := by
    intro m hm
    obtain ⟨hm',hb⟩ := Finset.mem_filter.mp hm
    have hmn : m < n := by omega
    obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hm'
    refine ⟨hmn,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hi).1,hmn⟩,?_⟩⟩
    rcases hr with he|hr
    · exact Or.inl he
    · exact Or.inr fun p hp hpm => lt_of_le_of_lt (Nat.sub_le_sub_right h m) (hr p hp hpm)
  calc
    past t D ≤ weight n S := by
      change weight t S ≤ weight n S
      unfold weight
      apply Finset.sum_le_sum
      intro m hm
      have := (hs m hm).1
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < n-m by omega))
        (by exact_mod_cast Nat.sub_le_sub_right h m)
    _ ≤ forcedWeight n := by
      unfold forcedWeight weight
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (hs m hm).2)
        (fun _ _ _ => by positivity)

/-- For each target the modulus may be chosen afresh, as large as desired.
Only one residue class needs to carry the tail. -/
theorem sparse_iff (b : Bool) (r : ℕ) (D : ℕ → ℕ) (hd : ∀ i, 0 < D i) :
    RoughDiverges b ↔ ∀ C : ℝ, ∀ I : ℕ, ∃ i ≥ I, ∃ K : ℕ, ∀ t ≥ K,
      D i ∣ t-r → C < past t (D i) := by
  classical
  constructor
  · intro h C I
    obtain ⟨K,hK⟩ := h (C + (D I : ℝ))
    refine ⟨I,le_rfl,K,?_⟩
    intro t ht _
    obtain ⟨A,hG⟩ := greedy_exists b t
    have hw : C + (D I : ℝ) < forcedWeight t := hK t ht A hG
    let S := (roughSet t).filter fun m => ¬ D I < t-m
    have hi : S ⊆ Finset.Ico (t-D I) t := by
      intro m hm
      obtain ⟨hm',hl⟩ := Finset.mem_filter.mp hm
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm').1).2
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    have hc : S.card ≤ D I := by
      have := Finset.card_le_card hi
      rw [Nat.card_Ico] at this
      omega
    have he : past t (D I) + weight t S = forcedWeight t :=
      Finset.sum_filter_add_sum_filter_not (s := roughSet t)
        (p := fun m => D I < t-m) (f := fun m => (1:ℝ) / ((t-m : ℕ) : ℝ))
    have hs : weight t S ≤ (D I : ℝ) := by
      calc
        weight t S ≤ ∑ _m ∈ S, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          have := (Finset.mem_Ico.mp (hi hm)).2
          exact div_le_self (by norm_num) (by exact_mod_cast (show 1 ≤ t-m by omega))
        _ = (S.card : ℝ) := by simp
        _ ≤ (D I : ℝ) := by exact_mod_cast hc
    linarith
  · intro h C
    obtain ⟨i,_,K,hK⟩ := h C 0
    refine ⟨K+r,?_⟩
    intro n hn _ _
    let u := (n-r) % D i
    have hu : u < D i := Nat.mod_lt _ (hd i)
    have hu' : u ≤ n-r := Nat.mod_le _ _
    have he : n+D i-u-r = (n-r-u)+D i := by omega
    have ht : D i ∣ n+D i-u-r := by
      rw [he]
      exact dvd_add (Nat.dvd_sub_mod _) (dvd_refl _)
    exact (hK (n+D i-u) (by omega) ht).trans_le (past_le (by omega) (by omega))


/-- At n = primorial (4^k), the entire nontrivial contribution from
one future expiry time is at most 1/k. This is uniform in T. -/
theorem expiry_cap {n T k : ℕ} (hn : n = primorial (4^k))
    (P : Finset ℕ) (h : ∀ p ∈ P, Live n (T,p) ∧ 1 < n-(T-p)) :
    (k : ℝ) * (∑ p ∈ P, (1:ℝ) / ((n-(T-p) : ℕ) : ℝ)) ≤ 1 := by
  let H : ℕ := 4^k
  have hH : 0 < H := pow_pos (by decide) _
  have row : ∀ p ∈ P, p.Prime ∧ p ∣ T ∧ H < n-(T-p) ∧ n-(T-p) < p ∧ T < 2*n := by
    intro p hp
    obtain ⟨hl,ha⟩ := h p hp
    change p < T ∧ T-p < n ∧ n < T ∧ (T-p).minFac = p at hl
    obtain ⟨ht,hm,hu,he⟩ := hl
    have hne : T-p ≠ 1 := by
      intro hx
      rw [hx,Nat.minFac_one] at he
      omega
    have hpp : p.Prime := by
      have hpr := Nat.minFac_prime hne
      rwa [he] at hpr
    have hpd : p ∣ T-p := by
      have hd := Nat.minFac_dvd (T-p)
      rwa [he] at hd
    have hpt := Nat.dvd_add hpd (dvd_refl p)
    rw [Nat.sub_add_cancel ht.le] at hpt
    have := Nat.le_of_dvd (by omega : 0 < T-p) hpd
    refine ⟨hpp,hpt,?_,by omega,by omega⟩
    by_contra! hsmall
    let a := n-(T-p)
    have hq : a.minFac.Prime := Nat.minFac_prime (show a ≠ 1 by unfold a; omega)
    have hqa := Nat.minFac_dvd a
    have hle : a.minFac ≤ a := Nat.minFac_le (by unfold a; omega)
    have hqn : a.minFac ∣ n := by
      rw [hn,primorial_eq_prod_primesLE]
      exact Finset.dvd_prod_of_mem (fun i : ℕ => i) (Nat.mem_primesLE.mpr ⟨hle.trans hsmall,hq⟩)
    have hqm := Nat.dvd_sub hqn hqa
    rw [show n-a=T-p by unfold a; omega] at hqm
    have hmin := Nat.minFac_le_of_dvd hq.two_le hqm
    unfold a at hle hmin
    omega
  by_cases h0 : P.Nonempty
  · obtain ⟨p,hp⟩ := h0
    have ht := (row p hp).2.2.2.2
    have hT := (h p hp).1.2.2.1
    change n < T at hT
    have hprod : (∏ q ∈ P, q) ∣ T :=
      Finset.prod_primes_dvd T (fun q hq => (row q hq).1.prime)
        (fun q hq => (row q hq).2.1)
    have hpow : (4:ℕ)^(k*P.card) < 4^(H+1) := by
      calc
        (4:ℕ)^(k*P.card) = ∏ _q ∈ P, H := by simp only [H,pow_mul,Finset.prod_const]
        _ ≤ ∏ q ∈ P, q := Finset.prod_le_prod fun q hq =>
          ((row q hq).2.2.1.trans (row q hq).2.2.2.1).le
        _ ≤ T := Nat.le_of_dvd (by omega) hprod
        _ < 4^(H+1) := by
          have hbound : n ≤ 4^H := by rw [hn]; exact primorial_le_four_pow H
          rw [pow_succ]
          omega
    have hcard : k*P.card ≤ H := by
      by_contra! he
      exact (not_le_of_gt hpow) (Nat.pow_le_pow_right (by decide) he)
    have hH' : (0:ℝ) < H := by exact_mod_cast hH
    calc
      _ ≤ (k:ℝ) * ∑ _q ∈ P, (1:ℝ) / H := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro q hq
        exact one_div_le_one_div_of_le hH' (by exact_mod_cast (row q hq).2.2.1.le)
      _ = (k:ℝ) * P.card / H := by
        rw [Finset.sum_const,nsmul_eq_mul]
        ring
      _ ≤ 1 := (div_le_iff₀ hH').mpr (by rw [one_mul]; exact_mod_cast hcard)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h0]

end Erdos460.DeepBlocks

#print axioms Erdos460.DeepBlocks.cumulative
#print axioms Erdos460.DeepBlocks.deep_blocks
#print axioms Erdos460.DeepBlocks.past_le
#print axioms Erdos460.DeepBlocks.sparse_iff
#print axioms Erdos460.DeepBlocks.expiry_cap
