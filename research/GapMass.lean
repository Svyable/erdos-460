import ProblemSpec

/-! An exact gap decomposition for the forced weight, with a short test for
the canonical blocker. All translates are evaluated at the same endpoint. -/
open scoped BigOperators
namespace Erdos460.GapMass

/-- Once p is a known prime divisor, test only smaller primes q satisfying
q²p ≤ m. The square test excludes the larger factor of a semiprime. -/
def gate (m p : ℕ) : Prop :=
  (m = p ∨ p ^ 2 ≤ m) ∧
    ∀ q : ℕ, q.Prime → q < p → q ^ 2 * p ≤ m → ¬ q ∣ m

theorem gate_iff {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hd : p ∣ m) :
    gate m p ↔ m.minFac = p := by
  constructor
  · rintro ⟨hsize, test⟩
    rcases hsize with he | hsq
    · rw [he, hp.minFac_eq]
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le hd)
    by_contra! hlt
    have hq := Nat.minFac_prime (show m ≠ 1 from fun e => hp.not_dvd_one (e ▸ hd))
    have hnd : ¬ m.minFac ∣ p := by
      intro h
      have hh := Nat.minFac_le_of_dvd hq.two_le h
      rw [hp.minFac_eq] at hh
      omega
    obtain ⟨k,hk⟩ := hd
    have pk : p ≤ k := by
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      rw [← hk, ← pow_two]
      exact hsq
    have dk : m.minFac ∣ k := (hq.dvd_mul.mp
      (show m.minFac ∣ p*k by rw [← hk]; exact Nat.minFac_dvd m)).resolve_left hnd
    have sk := Nat.minFac_le_of_dvd hq.two_le dk
    have nk : ¬ k.Prime := by
      intro h
      rw [h.minFac_eq] at sk
      omega
    have uk := Nat.minFac_sq_le_self (show 0 < k by have := hp.pos; omega) nk
    have uk' : k.minFac ^ 2 * p ≤ m := by
      calc
        _ ≤ k*p := Nat.mul_le_mul_right p uk
        _ = m := (Nat.mul_comm k p).trans hk.symm
    exact test k.minFac (Nat.minFac_prime (by have := hp.two_le; omega))
      (by omega) uk' (Nat.dvd_trans (Nat.minFac_dvd k) (by rw [hk]; exact Nat.dvd_mul_left k p))
  · intro e
    constructor
    · by_cases h : m.Prime
      · left
        exact h.minFac_eq.symm.trans e
      · right
        rw [← e]
        exact Nat.minFac_sq_le_self hm h
    · intro q hq hlt _ hdq
      have := Nat.minFac_le_of_dvd hq.two_le hdq
      omega

theorem gate_test_below_cube {q p m : ℕ} (hq : q.Prime) (hlt : q < p)
    (h : q ^ 2 * p ≤ m) : q ^ 3 < m := by
  rw [pow_succ]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt (pow_pos hq.pos _)) h

noncomputable def owners (n g : ℕ) : Finset ℕ := by
  classical
  exact (n-g).primeFactors.filter fun p => p < n-g ∧ gate (n-g-p) p

noncomputable def loss (n : ℕ) : ℝ :=
  ∑ g ∈ Finset.range n, ∑ p ∈ owners n g, (1 : ℝ) / ((g + p : ℕ) : ℝ)

def gap (n m : ℕ) : ℕ := n - m - m.minFac

private theorem bad_iff (n m : ℕ) :
    m ∈ Finset.Ico 1 n \ roughSet n ↔ 1 ≤ m ∧ m < n ∧ m ≠ 1 ∧ m.minFac ≤ n-m := by
  classical
  constructor
  · intro h
    obtain ⟨hi,hr⟩ := Finset.mem_sdiff.mp h
    have nr : ¬ Rough m (n-m) := fun r => hr (Finset.mem_filter.mpr ⟨hi,r⟩)
    obtain ⟨a,b⟩ := Finset.mem_Ico.mp hi
    refine ⟨a,b,fun e => nr (Or.inl e),?_⟩
    by_contra! hlt
    exact nr (Or.inr fun q hq hd => hlt.trans_le (Nat.minFac_le_of_dvd hq.two_le hd))
  · rintro ⟨a,b,ne,le⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨a,b⟩,?_⟩
    intro hr
    have r : Rough m (n-m) := (Finset.mem_filter.mp hr).2
    exact (Nat.not_lt_of_ge le) (r.resolve_left ne _ (Nat.minFac_prime ne) (Nat.minFac_dvd m))

/-- The translate is recovered from a single gap and its owner. -/
theorem loss_eq (n : ℕ) :
    loss n = weight n (Finset.Ico 1 n \ roughSet n) := by
  classical
  have maps (m : ℕ) (hm : m ∈ Finset.Ico 1 n \ roughSet n) :
      gap n m ∈ Finset.range n := by
    obtain ⟨pos,lt,_,_⟩ := (bad_iff n m).mp hm
    apply Finset.mem_range.mpr
    unfold gap
    omega
  unfold loss weight
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun m => (1 : ℝ) / ((n-m : ℕ) : ℝ))]
  apply Finset.sum_congr rfl
  intro g hg
  have gn := Finset.mem_range.mp hg
  have decode (p : ℕ) (hp : p ∈ owners n g) :
      0 < p ∧ p < n-g ∧ (n-g-p).minFac = p := by
    obtain ⟨h,lt,ok⟩ := Finset.mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors h
    have dvd := Nat.dvd_of_mem_primeFactors h
    exact ⟨prime.pos,lt,(gate_iff (by omega) prime
      (Nat.dvd_sub dvd (Nat.dvd_refl p))).mp ok⟩
  refine Finset.sum_bij (fun p _ => n-g-p) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨pos,lt,eq⟩ := decode p hp
    have ne : n-g-p ≠ 1 := by
      intro one
      have pp := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      rw [one,Nat.minFac_one] at eq
      omega
    refine Finset.mem_filter.mpr ⟨(bad_iff _ _).mpr ⟨by omega,by omega,ne,by omega⟩,?_⟩
    unfold gap
    omega
  · intro p hp q hq he
    have hp1 := (decode p hp).2.1
    have hq1 := (decode q hq).2.1
    omega
  · intro m hm
    obtain ⟨mb,mg⟩ := Finset.mem_filter.mp hm
    obtain ⟨a,b,ne,le⟩ := (bad_iff n m).mp mb
    change gap n m = g at mg
    unfold gap at mg
    have eq : n-g = m + m.minFac := by omega
    have back : n-g-m.minFac = m := by omega
    refine ⟨m.minFac,Finset.mem_filter.mpr ⟨?_,by omega,?_⟩,back⟩
    · exact (Nat.minFac_prime ne).mem_primeFactors
        (by rw [eq]; exact Nat.dvd_add (Nat.minFac_dvd m) (Nat.dvd_refl _)) (by omega)
    · rw [back]
      exact (gate_iff a (Nat.minFac_prime ne) (Nat.minFac_dvd m)).mpr rfl
  · intro p hp
    obtain ⟨_,lt,_⟩ := decode p hp
    rw [show n - (n-g-p) = g+p by omega]

theorem balance (n : ℕ) :
    loss n + ProblemSpec.forcedWeight n = weight n (Finset.Ico 1 n) := by
  classical
  rw [loss_eq]
  have sub : roughSet n ⊆ Finset.Ico 1 n := fun _ h => (Finset.mem_filter.mp h).1
  exact Finset.sum_sdiff (f := fun m => (1 : ℝ) / ((n-m : ℕ) : ℝ)) sub

theorem rough_iff (b : Bool) :
    ProblemSpec.RoughDiverges b ↔
      ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, loss n + C < weight n (Finset.Ico 1 n) := by
  constructor
  · intro h C
    obtain ⟨K,hK⟩ := h C
    refine ⟨K,fun n hn => ?_⟩
    obtain ⟨A,hA⟩ := greedy_exists b n
    rw [← balance]
    have hb : C < ProblemSpec.forcedWeight n := hK n hn A hA
    linarith
  · intro h C
    obtain ⟨K,hK⟩ := h C
    refine ⟨K,fun n hn _ _ => ?_⟩
    have hh := hK n hn
    rw [← balance] at hh
    change C < ProblemSpec.forcedWeight n
    linarith

/-- Discard the isolated case m = p. Every remaining term has p(p+1) ≤ n-g. -/
noncomputable def squareLoss (n : ℕ) : ℝ :=
  ∑ g ∈ Finset.range n, ∑ p ∈ owners n g,
    if p ^ 2 ≤ n-g-p then (1 : ℝ) / ((g + p : ℕ) : ℝ) else 0

theorem square_bracket (n : ℕ) :
    squareLoss n ≤ loss n ∧ loss n ≤ squareLoss n + 2 := by
  classical
  unfold loss squareLoss
  constructor
  · apply Finset.sum_le_sum
    intro g _
    apply Finset.sum_le_sum
    intro p _
    split
    · exact le_rfl
    · positivity
  · by_cases hn : n = 0
    · simp [hn]
    have np : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have two : (2 : ℝ) = ∑ _g ∈ Finset.range n, (2 : ℝ) / n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    rw [two, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro g hg
    have gn := Finset.mem_range.mp hg
    rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
    let k := (n-g)/2
    have unit (p : ℕ) (hp : p ∈ owners n g) :
        (1 : ℝ) / ((g+p : ℕ) : ℝ) -
          (if p ^ 2 ≤ n-g-p then (1 : ℝ) / ((g+p : ℕ) : ℝ) else 0) ≤
          if p = k then (2 : ℝ) / n else 0 := by
      obtain ⟨_,lt,ok⟩ := Finset.mem_filter.mp hp
      by_cases h : p ^ 2 ≤ n-g-p
      · rw [ite_eq_left h, sub_self]
        split
        · positivity
        · exact le_rfl
      · have eq : n-g-p = p := ok.1.resolve_right h
        have pk : p = k := by unfold k; omega
        rw [ite_eq_right h, sub_zero, ite_eq_left pk]
        have gp : (0 : ℝ) < ((g+p : ℕ) : ℝ) := by exact_mod_cast (show 0 < g+p by omega)
        apply (div_le_div_iff₀ gp np).mpr
        rw [one_mul]
        exact_mod_cast (show n ≤ 2 * (g+p) by omega)
    refine (Finset.sum_le_sum unit).trans ?_
    by_cases hk : k ∈ owners n g
    · simp [hk]
    · simp only [Finset.sum_ite_eq', ite_eq_right hk]
      positivity

/-- Only composite translates enter the remaining weighted gap estimate. -/
theorem rough_iff_square (b : Bool) :
    ProblemSpec.RoughDiverges b ↔
      ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, squareLoss n + C < weight n (Finset.Ico 1 n) := by
  rw [rough_iff]
  constructor
  · intro h C
    obtain ⟨K,hK⟩ := h C
    exact ⟨K,fun n hn => by linarith [(square_bracket n).1, hK n hn]⟩
  · intro h C
    obtain ⟨K,hK⟩ := h (C+2)
    exact ⟨K,fun n hn => by linarith [(square_bracket n).2, hK n hn]⟩

/-- The top translate is always rough: its offset is 1, below every prime. -/
theorem top_mem_roughSet {n : ℕ} (hn : 2 ≤ n) : n - 1 ∈ roughSet n := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  by_cases h : n - 1 = 1
  · exact Or.inl h
  · refine Or.inr fun p hp _ => ?_
    have := hp.two_le
    omega

/-- Elementary floor: the forced rough weight is at least 1 for every
endpoint `n ≥ 2`, contributed by the top translate alone. Sharp at `n = 2`.
This is a floor, not divergence: it does not settle part (iii). -/
theorem one_le_forcedWeight {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ ProblemSpec.forcedWeight n := by
  classical
  unfold ProblemSpec.forcedWeight weight
  have h := Finset.single_le_sum
    (f := fun m => (1 : ℝ) / ((n - m : ℕ) : ℝ))
    (fun m _ => by positivity) (top_mem_roughSet hn)
  rw [show n - (n - 1) = 1 by omega] at h
  simpa using h

/-- For odd endpoints the next translate is odd, so its least prime factor
exceeds its offset 2: the forced floor rises to `3 / 2`. Sharp at `n = 3`.
Even endpoints get no such term (`n - 2` is even), which is the parity
obstruction behind the primorial stall. -/
theorem three_halves_le_forcedWeight_of_odd {n : ℕ} (hn : 3 ≤ n)
    (hodd : Odd n) : 3 / 2 ≤ ProblemSpec.forcedWeight n := by
  classical
  have htop : n - 1 ∈ roughSet n := top_mem_roughSet (by omega)
  have hnext : n - 2 ∈ roughSet n := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    by_cases h : n - 2 = 1
    · exact Or.inl h
    · refine Or.inr fun p hp hd => ?_
      have hp2 : p ≠ 2 := by
        rintro rfl
        obtain ⟨k, hk⟩ := hodd
        obtain ⟨j, hj⟩ := hd
        omega
      have := hp.two_le
      omega
  have hsub : ({n - 1, n - 2} : Finset ℕ) ⊆ roughSet n := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact htop
    · exact hnext
  unfold ProblemSpec.forcedWeight weight
  have hsum : ∑ m ∈ ({n - 1, n - 2} : Finset ℕ), (1 : ℝ) / ((n - m : ℕ) : ℝ)
      = 3 / 2 := by
    rw [Finset.sum_pair (by omega : n - 1 ≠ n - 2),
      show n - (n - 1) = 1 by omega, show n - (n - 2) = 2 by omega]
    norm_num
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun m _ _ => by positivity)

/-- For even endpoints not divisible by 3, the translate at offset 3 is
odd and not divisible by 3, so every prime divisor exceeds 3: the forced
floor is `1 + 1/3 = 4/3`. Sharp at `n = 4`. The hypothesis is essential:
roughness is strict (`minFac > offset`), so at `n = 6` the offset-3
translate `3` is not rough and the forced weight is only `6/5 < 4/3`
(falsifier control in `check_gap_mass.py`). -/
theorem four_thirds_le_forcedWeight_of_even {n : ℕ} (hn : 4 ≤ n)
    (heven : Even n) (h3 : ¬ 3 ∣ n) :
    4 / 3 ≤ ProblemSpec.forcedWeight n := by
  classical
  have htop : n - 1 ∈ roughSet n := top_mem_roughSet (by omega)
  have hthird : n - 3 ∈ roughSet n := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    by_cases h : n - 3 = 1
    · exact Or.inl h
    · refine Or.inr fun p hp hd => ?_
      have hp2 : p ≠ 2 := by
        rintro rfl
        obtain ⟨k, hk⟩ := heven
        obtain ⟨j, hj⟩ := hd
        omega
      have hp3 : p ≠ 3 := by
        rintro rfl
        apply h3
        obtain ⟨j, hj⟩ := hd
        exact ⟨j + 1, by omega⟩
      have := hp.two_le
      omega
  have hsub : ({n - 1, n - 3} : Finset ℕ) ⊆ roughSet n := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact htop
    · exact hthird
  unfold ProblemSpec.forcedWeight weight
  have hsum : ∑ m ∈ ({n - 1, n - 3} : Finset ℕ), (1 : ℝ) / ((n - m : ℕ) : ℝ)
      = 4 / 3 := by
    rw [Finset.sum_pair (by omega : n - 1 ≠ n - 3),
      show n - (n - 1) = 1 by omega, show n - (n - 3) = 3 by omega]
    norm_num
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun m _ _ => by positivity)

/-- The offset at the least prime not dividing `n` is always rough:
a prime divisor `q ≤ p` of `n - p` either is `p`, forcing `p ∣ n`, or is
smaller, hence divides `n` by minimality and then divides `p`. This is
the mechanism behind the `3/2` (odd `n`, `p = 2`), `4/3` (even `n`,
`3 ∤ n`, `p = 3`) and `6/5` (`6 ∣ n`, `5 ∤ n`, `p = 5`) floors above,
and it explains the primorial stall: when every small prime divides `n`
the least nondivisor is large, so this floor tends to `1` and cannot by
itself give a uniform constant above `1`. -/
theorem sub_least_nondivisor_mem_roughSet {n p : ℕ} (hp : p.Prime)
    (hpn : ¬ p ∣ n) (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hlt : p < n) : n - p ∈ roughSet n := by
  classical
  have hp2 := hp.two_le
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [show n - (n - p) = p by omega]
  by_cases h : n - p = 1
  · exact Or.inl h
  · refine Or.inr fun q hq hd => ?_
    by_contra hnot
    have hle : q ≤ p := Nat.le_of_not_lt hnot
    rcases lt_or_eq_of_le hle with hqp | heq
    · have hqdvd : q ∣ p := by
        have h1 : q ∣ n - (n - p) := Nat.dvd_sub (hmin q hq hqp) hd
        rwa [show n - (n - p) = p by omega] at h1
      have he : p = q := (hp.dvd_iff_eq hq.ne_one).mp hqdvd
      omega
    · have hd' : p ∣ n - p := heq ▸ hd
      exact hpn (by
        have h1 : p ∣ n - p + p := Nat.dvd_add hd' (Nat.dvd_refl p)
        rwa [show n - p + p = n by omega] at h1)

/-- Unified forced floor `1 + 1 / p` at the least prime nondivisor `p`
of `n` (top translate plus offset `p`). Sharp at `n = 6`, `p = 5`,
where the forced weight is exactly `6 / 5`. The hypothesis `p < n` is
essential: at `n = 2` the least nondivisor is `3` and the forced weight
is `1 < 4 / 3` (falsifier control in `check_gap_mass.py`). A floor only:
it does not settle part (iii), whose wall remains
`weight (Ico 1 n) - squareLoss n → ∞`. -/
theorem one_add_inv_le_forcedWeight_of_least_nondivisor {n p : ℕ}
    (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n) (hlt : p < n) :
    1 + 1 / (p : ℝ) ≤ ProblemSpec.forcedWeight n := by
  classical
  have htop : n - 1 ∈ roughSet n := top_mem_roughSet (by
    have := hp.two_le; omega)
  have hsub : ({n - 1, n - p} : Finset ℕ) ⊆ roughSet n := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact htop
    · exact sub_least_nondivisor_mem_roughSet hp hpn hmin hlt
  unfold ProblemSpec.forcedWeight weight
  have hsum : ∑ m ∈ ({n - 1, n - p} : Finset ℕ), (1 : ℝ) / ((n - m : ℕ) : ℝ)
      = 1 + 1 / (p : ℝ) := by
    rw [Finset.sum_pair (by have := hp.two_le; omega : n - 1 ≠ n - p),
      show n - (n - 1) = 1 by omega, show n - (n - p) = p by omega]
    norm_num
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun m _ _ => by positivity)

/-- Converse gap: no offset strictly between `1` and the least prime
nondivisor `p` is rough. The least prime factor of such an offset `a`
is `< p`, hence divides `n`, and divides `a`, so it divides `n - a`
while being `≤ a`. Together with the previous theorem, `p` is exactly
the first rough offset after the top translate — the primorial gap is
exact, not approximate. -/
theorem not_mem_roughSet_of_between_one_and_least_nondivisor {n p a : ℕ}
    (_hp : p.Prime) (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hlt : p < n) (ha1 : 1 < a) (hap : a < p) :
    n - a ∉ roughSet n := by
  classical
  intro hmem
  have hrough : Rough (n - a) (n - (n - a)) := (Finset.mem_filter.mp hmem).2
  rw [show n - (n - a) = a by omega] at hrough
  have hq : a.minFac.Prime := Nat.minFac_prime (by omega)
  have hqle : a.minFac ≤ a := Nat.minFac_le (by omega)
  have hqdvd : a.minFac ∣ n - a :=
    Nat.dvd_sub (hmin a.minFac hq (by omega)) (Nat.minFac_dvd a)
  rcases hrough with h1 | hgt
  · omega
  · exact absurd (hgt a.minFac hq hqdvd) (by omega)

/-- General form of the gap: any offset `a > 1` whose least prime factor
is below the least prime nondivisor `p` is not rough, at every scale.
That factor divides both `n` (by minimality of `p`) and `a`, hence
divides `n - a` while being `≤ a`. The `(1, p)` gap is the special case
`a.minFac ≤ a < p`. -/
theorem not_mem_roughSet_of_minFac_lt {n p a : ℕ}
    (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (ha1 : 1 < a) (han : a < n) (hlt : a.minFac < p) :
    n - a ∉ roughSet n := by
  classical
  intro hmem
  have hrough : Rough (n - a) (n - (n - a)) := (Finset.mem_filter.mp hmem).2
  rw [show n - (n - a) = a by omega] at hrough
  have hq : a.minFac.Prime := Nat.minFac_prime (by omega)
  have hqle : a.minFac ≤ a := Nat.minFac_le (by omega)
  have hqdvd : a.minFac ∣ n - a :=
    Nat.dvd_sub (hmin a.minFac hq hlt) (Nat.minFac_dvd a)
  rcases hrough with h1 | hgt
  · exact hq.not_dvd_one (h1 ▸ hqdvd)
  · exact absurd (hgt a.minFac hq hqdvd) (by omega)

/-- Below twice the least prime nondivisor, every rough offset after the
top translate is prime: a composite `a < 2p` has `a.minFac ≤ a / 2 < p`,
so the previous theorem kills it. In particular the second rough offset
(if any) in `(p, 2p)` is a prime offset, and no composite offset in that
window can rescue the primorial stall. The bound is sharp: at `a = 2p`
roughness returns, e.g. `n = 9`, `p = 2`, `a = 4`, `n - a = 5`
(boundary control in `check_gap_mass.py`). -/
theorem prime_of_mem_roughSet_lt_two_mul {n p a : ℕ}
    (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hmem : n - a ∈ roughSet n) (hlt : a < 2 * p) :
    a = 1 ∨ a.Prime := by
  classical
  by_cases ha1 : a = 1
  · exact Or.inl ha1
  right
  by_contra hnp
  have hi := (Finset.mem_filter.mp hmem).1
  rw [Finset.mem_Ico] at hi
  have ha : 1 < a := by
    rcases Nat.lt_trichotomy a 1 with h | h | h
    · interval_cases a
      simp at hi
    · exact absurd h ha1
    · exact h
  have han : a < n := by omega
  obtain ⟨k, hk⟩ := Nat.minFac_dvd a
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_trichotomy k 2 with h | h | h
    · interval_cases k
      · simp at hk; omega
      · rw [mul_one] at hk
        exact False.elim (hnp (hk ▸ Nat.minFac_prime (by omega)))
    · omega
    · omega
  have hle : 2 * a.minFac ≤ a := by
    calc 2 * a.minFac ≤ k * a.minFac := Nat.mul_le_mul_right _ hk2
    _ = a := by rw [mul_comm]; exact hk.symm
  exact not_mem_roughSet_of_minFac_lt hmin ha han (by omega) hmem


/-- Second-offset dichotomy below `p ^ 2`, priced in blocker residues.
Either some prime offset `r` with `p < r < p ^ 2` is rough (a genuine
second forced offset), or every such prime is killed by a blocker prime
`q` with `p ≤ q ≤ r` and `q ∣ n - r`, i.e. the residue condition
`n ≡ r (mod q)`. No prime below `p` can block: it divides `n` but not
the prime `r > p`. This is the exact budget the adversary must spend to
keep the forced floor at `1 + 1 / p` through the whole window; it does
not settle (iii), whose wall is pricing these residues across bands. -/
theorem second_offset_dichotomy {n p : ℕ}
    (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hn : p ^ 2 ≤ n) :
    (∃ r : ℕ, r.Prime ∧ p < r ∧ r < p ^ 2 ∧ n - r ∈ roughSet n) ∨
    (∀ r : ℕ, r.Prime → p < r → r < p ^ 2 →
      ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ q ≤ r ∧ q ∣ n - r) := by
  classical
  by_cases h : ∃ r : ℕ, r.Prime ∧ p < r ∧ r < p ^ 2 ∧ n - r ∈ roughSet n
  · exact Or.inl h
  right
  intro r hr hpr hrp
  have hnot : n - r ∉ roughSet n := fun hm => h ⟨r, hr, hpr, hrp, hm⟩
  have hr2 := hr.two_le
  have hne1 : n - r ≠ 1 := by
    intro h1
    exact hnot (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by nlinarith [hr.two_le], by nlinarith⟩, Or.inl h1⟩)
  refine ⟨(n - r).minFac, Nat.minFac_prime hne1, ?_, ?_, Nat.minFac_dvd _⟩
  · by_contra hlt
    have hlt' : (n - r).minFac < p := Nat.lt_of_not_le hlt
    have hq := Nat.minFac_prime hne1
    have hqdvd : (n - r).minFac ∣ r := by
      have h1 := Nat.dvd_sub (hmin _ hq hlt') (Nat.minFac_dvd _)
      rwa [show n - (n - r) = r by omega] at h1
    have he : r = (n - r).minFac := (hr.dvd_iff_eq hq.ne_one).mp hqdvd
    omega
  · by_contra hgt
    have hgt' : r < (n - r).minFac := Nat.lt_of_not_le hgt
    exact hnot (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        Or.inr fun q hq hd => by
          have := Nat.minFac_le_of_dvd hq.two_le hd
          omega⟩)

/-- A non-self blocker does not divide `n`: if `q < r`, `q ∣ n` and
`q ∣ n - r` then `q ∣ r`, forcing `q = r`. So every killed prime offset
is paid for either by self-divisibility `r ∣ n` (the skip-`p` shape) or
by a residue condition at a prime nondivisor `q ∈ [p, r)` — itself a
candidate offset the adversary must also kill. Falsifier control:
`n = 12`, `p = 5`, `r = 7` is killed by `q = 5`, and `5 ∤ 12`. -/
theorem blocker_not_dvd_n_of_lt {n q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hlt : q < r) (hd : q ∣ n - r) (hrn : r ≤ n) : ¬ q ∣ n := by
  intro hqn
  have h : q ∣ r := by
    have h1 := Nat.dvd_sub hqn hd
    rwa [show n - (n - r) = r by omega] at h1
  have he : r = q := (hr.dvd_iff_eq hq.ne_one).mp h
  omega

/-- Weight form of the dichotomy's first horn: a second rough prime
offset `r ∈ (p, p ^ 2)` raises the forced floor above
`1 + 1 / p + 1 / p ^ 2`. Hence a stall at or below that floor through
the window forces the full blocker-residue budget of
`second_offset_dichotomy`. -/
theorem forcedWeight_gt_of_second_offset {n p r : ℕ}
    (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hr : r.Prime) (hpr : p < r) (hrp : r < p ^ 2)
    (hmem : n - r ∈ roughSet n) (hn : p ^ 2 ≤ n) :
    1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 < ProblemSpec.forcedWeight n := by
  classical
  have hp2 := hp.two_le
  have hsub : ({n - 1, n - p, n - r} : Finset ℕ) ⊆ roughSet n := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact top_mem_roughSet (by nlinarith)
    · exact sub_least_nondivisor_mem_roughSet hp hpn hmin (by nlinarith)
    · exact hmem
  have hle : 1 + 1 / (p : ℝ) + 1 / (r : ℝ) ≤ ProblemSpec.forcedWeight n := by
    unfold ProblemSpec.forcedWeight weight
    have hsum : ∑ m ∈ ({n - 1, n - p, n - r} : Finset ℕ),
          (1 : ℝ) / ((n - m : ℕ) : ℝ)
        = 1 + 1 / (p : ℝ) + 1 / (r : ℝ) := by
      have hplt : p < n := by nlinarith
      have hrlt : r < n := by omega
      rw [Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact not_or.mpr ⟨by omega, by omega⟩),
        Finset.sum_pair (by omega : n - p ≠ n - r),
        show n - (n - 1) = 1 by omega, show n - (n - p) = p by omega,
        show n - (n - r) = r by omega]
      simp only [Nat.cast_one, one_div, inv_one]
      exact (add_assoc _ _ _).symm
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun m _ _ => by positivity)
  have hlt : (1 : ℝ) / (p : ℝ) ^ 2 < 1 / (r : ℝ) := by
    apply one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hr.pos)
    exact_mod_cast hrp
  linarith
/-- A prime offset dividing `n` blocks itself: `r ∣ n - r` with `r ≤ r`,
so `n - r` is not rough. This is the adversary's move in the prime-offset
residue game: to kill a prime offset `r` in `(p, 2p)`, where `p` is the
least prime nondivisor of `n`, it suffices to also divide `n` by `r`
itself — a larger blocker than every prime below `p`. -/
theorem not_mem_roughSet_of_prime_dvd {n r : ℕ} (hr : r.Prime)
    (hd : r ∣ n) (hlt : r < n) : n - r ∉ roughSet n := by
  classical
  intro hmem
  have hrough : Rough (n - r) (n - (n - r)) := (Finset.mem_filter.mp hmem).2
  rw [show n - (n - r) = r by omega] at hrough
  rcases hrough with h1 | hgt
  · have : r ∣ 1 := by
      have h := Nat.dvd_sub hd (Nat.dvd_refl r)
      rwa [h1] at h
    exact hr.not_dvd_one this
  · exact absurd (hgt r hr (Nat.dvd_sub hd (Nat.dvd_refl r))) (by omega)

/-- The adversary wins the whole `(p, 2p)` window: if every prime below
`p` divides `n`, `p` does not, and every prime strictly between `p` and
`2p` also divides `n` (the skip-`p` primorial shape, e.g. the product of
all primes `< 2p` other than `p`), then the only rough offsets below `2p`
are the top translate `1` and `p` itself. Composites below `2p` die by
their least prime factor, primes in `(1, p)` by the exact gap, and
primes in `(p, 2p)` block themselves. So no second forced offset exists
in `(p, 2p)` in general: the `1 + 1 / p` floor cannot be improved from
this window alone. The window is sharp — rough offsets at or above `2p`
return in the controls (`check_gap_mass.py`: skip-`p` primorials have
rough prime offsets in `(2p, 3p)`), and the plain primorial (primes
below `p` only) leaves every prime in `(p, 2p)` rough in the same
controls, so the extra divisibility is load-bearing. -/
theorem rough_offsets_lt_two_mul_eq {n p a : ℕ} (hp : p.Prime)
    (hpn : ¬ p ∣ n) (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hkill : ∀ r : ℕ, r.Prime → p < r → r < 2 * p → r ∣ n)
    (hlt : p < n) (ha : a < 2 * p) :
    n - a ∈ roughSet n ↔ a = 1 ∨ a = p := by
  classical
  constructor
  · intro hmem
    rcases prime_of_mem_roughSet_lt_two_mul hmin hmem ha with h1 | hprime
    · exact Or.inl h1
    · rcases lt_trichotomy a p with hlt' | heq | hgt
      · exact absurd hmem
          (not_mem_roughSet_of_between_one_and_least_nondivisor hp hmin hlt
            hprime.one_lt hlt')
      · exact Or.inr heq
      · have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1
        exact absurd hmem
          (not_mem_roughSet_of_prime_dvd hprime (hkill a hprime hgt ha)
            (by omega))
  · rintro (rfl | rfl)
    · exact top_mem_roughSet (by have := hp.two_le; omega)
    · exact sub_least_nondivisor_mem_roughSet hp hpn hmin hlt

/-- The prime-only window extends from `2p` to `p ^ 2`: a composite
offset `a < p ^ 2` has `a.minFac ^ 2 ≤ a`, so `a.minFac < p` and the
general gap theorem kills it. Hence every rough offset below `p ^ 2`
other than the top translate is prime. Sharp: `a = p ^ 2` itself can be
rough (next theorems), so `p ^ 2` is the exact end of the prime-only
window, not `2p`. -/
theorem prime_of_mem_roughSet_lt_sq {n p a : ℕ}
    (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hmem : n - a ∈ roughSet n) (hlt : a < p ^ 2) :
    a = 1 ∨ a.Prime := by
  classical
  by_cases ha1 : a = 1
  · exact Or.inl ha1
  right
  by_contra hnp
  have hi := (Finset.mem_filter.mp hmem).1
  rw [Finset.mem_Ico] at hi
  have ha : 1 < a := by
    rcases Nat.lt_trichotomy a 1 with h | h | h
    · interval_cases a
      simp at hi
    · exact absurd h ha1
    · exact h
  have han : a < n := by omega
  have hsq : a.minFac ^ 2 ≤ a := Nat.minFac_sq_le_self (by omega) hnp
  have hlt' : a.minFac < p := by
    by_contra hge
    push Not at hge
    have := Nat.pow_le_pow_left hge 2
    omega
  exact not_mem_roughSet_of_minFac_lt hmin ha han hlt' hmem

/-- Exact kill characterization at every scale `X ≤ p ^ 2`, generalizing
the `(p, 2p)` window: if every prime in `(p, X)` divides `n` (self-block),
the only rough offsets below `X` are `1` and `p`. The adversary can in
principle extend the kill window all the way to `p ^ 2`, but only by
spending divisibility by every prime in `(p, p ^ 2)` — or, by the blocker
theorem below, an equivalent residue budget. -/
theorem rough_offsets_lt_eq_of_kill {n p X a : ℕ} (hp : p.Prime)
    (hpn : ¬ p ∣ n) (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hkill : ∀ r : ℕ, r.Prime → p < r → r < X → r ∣ n)
    (hlt : p < n) (hX : X ≤ p ^ 2) (ha : a < X) :
    n - a ∈ roughSet n ↔ a = 1 ∨ a = p := by
  classical
  constructor
  · intro hmem
    have han : a < n := by
      have hi := (Finset.mem_filter.mp hmem).1
      rw [Finset.mem_Ico] at hi
      omega
    rcases prime_of_mem_roughSet_lt_sq hmin hmem (by omega) with h1 | hprime
    · exact Or.inl h1
    · rcases lt_trichotomy a p with hlt' | heq | hgt
      · exact absurd hmem
          (not_mem_roughSet_of_between_one_and_least_nondivisor hp hmin hlt
            hprime.one_lt hlt')
      · exact Or.inr heq
      · have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1
        exact absurd hmem
          (not_mem_roughSet_of_prime_dvd hprime (hkill a hprime hgt ha)
            (by omega))
  · rintro (rfl | rfl)
    · exact top_mem_roughSet (by have := hp.two_le; omega)
    · exact sub_least_nondivisor_mem_roughSet hp hpn hmin hlt

/-- Blocker localization — the adversary's budget, priced exactly. A prime
offset `r > p` that is not rough must be killed by a prime blocker
`q ∈ [p, r]` with `q ∣ n - r`, i.e. `n ≡ r (mod q)`. No prime below `p`
can block (it divides `n` but not `r`), so every killed prime offset in
`(p, p ^ 2)` consumes a residue condition at a prime in `[p, r]`;
self-divisibility `r ∣ n` is the special case `q = r`, not the only move
(falsifier control: `n = 12`, `p = 5`, `r = 7` is killed by `q = 5`
with `7 ∤ 12`). -/
theorem exists_blocker_of_prime_not_mem_roughSet {n p r : ℕ}
    (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hr : r.Prime) (hpr : p < r) (hlt : r < n)
    (hnot : n - r ∉ roughSet n) :
    ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ q ≤ r ∧ q ∣ n - r := by
  classical
  have hr2 := hr.two_le
  have hne1 : n - r ≠ 1 := by
    intro h1
    exact hnot (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Or.inl h1⟩)
  refine ⟨(n - r).minFac, Nat.minFac_prime hne1, ?_, ?_, Nat.minFac_dvd _⟩
  · by_contra hlt'
    push Not at hlt'
    have hq := Nat.minFac_prime hne1
    have hqdvd : (n - r).minFac ∣ r := by
      have h := Nat.dvd_sub (hmin _ hq hlt') (Nat.minFac_dvd _)
      rwa [show n - (n - r) = r by omega] at h
    have he : r = (n - r).minFac := (hr.dvd_iff_eq hq.ne_one).mp hqdvd
    omega
  · by_contra hgt
    push Not at hgt
    exact hnot (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        Or.inr fun q hq hd => by
          have := Nat.minFac_le_of_dvd hq.two_le hd
          omega⟩)

/-- The kill window's endpoint fights back: if the adversary kills every
prime in `(p, p ^ 2)` by divisibility, the composite offset `p ^ 2` is
forced rough. Every prime blocker `q ≤ p ^ 2` either divides `n` and not
`p ^ 2` (for `q ≠ p`), or is `p` itself, which does not divide `n - p ^ 2`
since `p ∤ n`. So extending the kill to `p ^ 2` buys a forced `1 / p ^ 2`
term; killing `p ^ 2` instead requires spending a residue condition
`n ≡ p ^ 2 (mod q)` at some prime `q ≤ p ^ 2`, `q ≠ p`, which then does
not self-block `q`. That trade is the exact wall of this window. -/
theorem sq_sub_mem_roughSet_of_kill {n p : ℕ} (hp : p.Prime)
    (hpn : ¬ p ∣ n) (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hkill : ∀ q : ℕ, q.Prime → p < q → q < p ^ 2 → q ∣ n)
    (hlt : p ^ 2 < n) : n - p ^ 2 ∈ roughSet n := by
  classical
  have hp2 := hp.two_le
  have hp2sq : 4 ≤ p ^ 2 := by nlinarith
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [show n - (n - p ^ 2) = p ^ 2 by omega]
  by_cases h1 : n - p ^ 2 = 1
  · exact Or.inl h1
  · refine Or.inr fun q hq hd => ?_
    by_contra hle
    push Not at hle
    have hqp : q ≠ p := by
      rintro rfl
      apply hpn
      have h := Nat.dvd_add hd (dvd_pow_self q (by norm_num : 2 ≠ 0))
      rwa [show n - q ^ 2 + q ^ 2 = n by omega] at h
    have hq2 : q ≠ p ^ 2 := by
      intro h
      rw [h] at hq
      have hdvd : p ∣ p ^ 2 := dvd_pow_self p (by norm_num : 2 ≠ 0)
      have h' : p = p ^ 2 := ((hq.dvd_iff_eq hp.ne_one).mp hdvd).symm
      nlinarith
    have hqn : q ∣ n := by
      rcases lt_trichotomy q p with h | h | h
      · exact hmin q hq h
      · exact absurd h hqp
      · exact hkill q hq h (by omega)
    have hdvd : q ∣ p ^ 2 := by
      have h := Nat.dvd_sub hqn hd
      rwa [show n - (n - p ^ 2) = p ^ 2 by omega] at h
    rw [pow_two] at hdvd
    rcases hq.dvd_mul.mp hdvd with h | h
    · exact hqp (((hp.dvd_iff_eq hq.ne_one).mp h).symm)
    · exact hqp (((hp.dvd_iff_eq hq.ne_one).mp h).symm)

/-- Forced floor under the full kill shape: `1 + 1 / p + 1 / p ^ 2`,
from offsets `1`, `p`, `p ^ 2`. Together with
`rough_offsets_lt_eq_of_kill` at `X = p ^ 2`, the rough offsets at or
below `p ^ 2` are exactly `{1, p, p ^ 2}` in this shape — the adversary's
best divisibility-only stall still pays `1 / p ^ 2` at the window's edge.
A floor in a special shape only: it does not settle part (iii), whose
wall remains pricing residue blockers across successive bands. -/
theorem one_add_inv_add_inv_sq_le_forcedWeight_of_kill {n p : ℕ}
    (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (hkill : ∀ q : ℕ, q.Prime → p < q → q < p ^ 2 → q ∣ n)
    (hlt : p ^ 2 < n) :
    1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 ≤ ProblemSpec.forcedWeight n := by
  classical
  have hp2 := hp.two_le
  have hp2sq : 4 ≤ p ^ 2 := by nlinarith
  have hplt : p < p ^ 2 := by nlinarith
  have hpn2 : p < n := by omega
  have hsub : ({n - 1, n - p, n - p ^ 2} : Finset ℕ) ⊆ roughSet n := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact top_mem_roughSet (by omega)
    · exact sub_least_nondivisor_mem_roughSet hp hpn hmin hpn2
    · exact sq_sub_mem_roughSet_of_kill hp hpn hmin hkill hlt
  unfold ProblemSpec.forcedWeight weight
  have hsum : ∑ m ∈ ({n - 1, n - p, n - p ^ 2} : Finset ℕ),
        (1 : ℝ) / ((n - m : ℕ) : ℝ)
      = 1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 := by
    rw [Finset.sum_insert (by simp; constructor <;> omega),
      Finset.sum_pair (by omega : n - p ≠ n - p ^ 2),
      show n - (n - 1) = 1 by omega, show n - (n - p) = p by omega,
      show n - (n - p ^ 2) = p ^ 2 by omega]
    push_cast
    ring
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun m _ _ => by positivity)

/-- Corollary in loss coordinates: the gap loss never reaches the full
harmonic weight; it falls short by at least the forced floor. -/
theorem loss_add_one_le {n : ℕ} (hn : 2 ≤ n) :
    loss n + 1 ≤ weight n (Finset.Ico 1 n) := by
  have hb := balance n
  have hf := one_le_forcedWeight hn
  linarith

example : gate 45 3 := by
  refine ⟨Or.inr (by decide),?_⟩
  intro q hq hlt _ hd
  have := hq.two_le
  have he : q = 2 := by omega
  subst q
  exact (by decide : ¬ 2 ∣ (45 : ℕ)) hd

example : ¬ gate 45 5 := fun h => h.2 3 (by decide) (by decide) (by decide) (by decide)

/-- FALSIFIER for rough-blocker pricing: a killed prime offset need not
have a *rough* blocker. At `n = 32` (least prime nondivisor `p = 3`),
prime offset `r = 7` is killed by blocker `q = 5` (`5 ∣ 32 - 7`), but
offset `5` is itself not rough (`3 ∣ 32 - 5 = 27`), and the only other
candidate `q = 3` does not divide `32 - 7 = 25`. So kill capacity cannot
be priced by charging each killed prime to a rough prime below it; the
blocker chain `7 ← 5 ← 3` does not compose residues. Pricing must use
all prime nondivisors `q` (rough or killed), not rough ones only. -/
theorem not_exists_rough_blocker_32 :
    ¬ ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q < 7 ∧ q ∣ 32 - 7 ∧
      32 - q ∈ roughSet 32 := by
  classical
  rintro ⟨q, hq, h3, h7, hd, hmem⟩
  interval_cases q
  · norm_num at hd
  · norm_num at hq
  · have hrough : Rough (32 - 5) (32 - (32 - 5)) :=
      (Finset.mem_filter.mp hmem).2
    rcases hrough with h1 | hgt
    · norm_num at h1
    · have := hgt 3 (by norm_num) (by norm_num)
      norm_num at this
  · norm_num at hq

end Erdos460.GapMass

#print axioms Erdos460.GapMass.gate_iff
#print axioms Erdos460.GapMass.gate_test_below_cube
#print axioms Erdos460.GapMass.loss_eq
#print axioms Erdos460.GapMass.balance
#print axioms Erdos460.GapMass.rough_iff
#print axioms Erdos460.GapMass.square_bracket
#print axioms Erdos460.GapMass.rough_iff_square
#print axioms Erdos460.GapMass.one_le_forcedWeight
#print axioms Erdos460.GapMass.three_halves_le_forcedWeight_of_odd
#print axioms Erdos460.GapMass.loss_add_one_le
#print axioms Erdos460.GapMass.four_thirds_le_forcedWeight_of_even
#print axioms Erdos460.GapMass.sub_least_nondivisor_mem_roughSet
#print axioms Erdos460.GapMass.one_add_inv_le_forcedWeight_of_least_nondivisor
#print axioms Erdos460.GapMass.not_mem_roughSet_of_between_one_and_least_nondivisor
#print axioms Erdos460.GapMass.not_mem_roughSet_of_minFac_lt
#print axioms Erdos460.GapMass.prime_of_mem_roughSet_lt_two_mul
#print axioms Erdos460.GapMass.second_offset_dichotomy
#print axioms Erdos460.GapMass.blocker_not_dvd_n_of_lt
#print axioms Erdos460.GapMass.forcedWeight_gt_of_second_offset
#print axioms Erdos460.GapMass.not_mem_roughSet_of_prime_dvd
#print axioms Erdos460.GapMass.rough_offsets_lt_two_mul_eq
#print axioms Erdos460.GapMass.prime_of_mem_roughSet_lt_sq
#print axioms Erdos460.GapMass.rough_offsets_lt_eq_of_kill
#print axioms Erdos460.GapMass.exists_blocker_of_prime_not_mem_roughSet
#print axioms Erdos460.GapMass.sq_sub_mem_roughSet_of_kill
#print axioms Erdos460.GapMass.one_add_inv_add_inv_sq_le_forcedWeight_of_kill
#print axioms Erdos460.GapMass.not_exists_rough_blocker_32
