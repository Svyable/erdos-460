module
public import ErdosAverageCertificates.Foundations.Extremal
public import ErdosAverageCertificates.Certificates.DivisorBudget
public import PrimeNumberTheoremAnd.BrunTitchmarsh
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section


/-!
# Fixed-power tails

This file formalizes Corollary `cor:power-tail`.  We first prove an exact
natural-cutoff inequality.  Its only residual term is a finite shifted-rough
sum.  A minimal consequence of the proved Selberg-sieve estimate in
`PrimeNumberTheoremAnd.BrunTitchmarsh` bounds that residual uniformly on
scaled dyadic blocks.  Finally we substitute `Y = ceil (n^theta)` and quantify
the paper's `O_theta(1)` as an explicit existential constant.
-/

open scoped BigOperators
open Filter Asymptotics

namespace ErdosAverageCertificates

noncomputable section

/-- The selected tail at natural distance cutoff `Y`. -/
noncomputable def powerTailWeightR (n Y : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ a ∈ A with Y ≤ n - a, 1 / ((n - a : ℕ) : ℝ)

/-- Reciprocal primes in the paper's interval `Y ≤ p < n`. -/
def powerTailPrimeSumR (n Y : ℕ) : ℝ :=
  ∑ p ∈ n.primesBelow with Y ≤ p, 1 / (p : ℝ)

/-- All shifted-rough distances at or above the natural cutoff. -/
noncomputable def roughPowerDistances (n Y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico Y n).filter fun d ↦ IsRough (n - d) d

/-- Reciprocal weight of all shifted-rough distances at or above `Y`. -/
noncomputable def roughPowerResidualR (n Y : ℕ) : ℝ :=
  ∑ d ∈ roughPowerDistances n Y, 1 / (d : ℝ)

@[simp]
theorem mem_roughPowerDistances {n Y d : ℕ} :
    d ∈ roughPowerDistances n Y ↔
      Y ≤ d ∧ d < n ∧ IsRough (n - d) d := by
  classical
  simp [roughPowerDistances, and_assoc]

/-! The three classes in the paper's prime-assignment argument. -/

/-- Elements of `A` whose shifted distance is at least `Y`. -/
noncomputable def powerTailSet (n Y : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact A.filter fun a ↦ Y ≤ n - a

/-- Tail elements rough at their own shifted distance. -/
noncomputable def roughPowerTailSet (n Y : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact (powerTailSet n Y A).filter fun a ↦ IsRough a (n - a)

/-- Nonrough tail elements whose least prime factor is at least `Y`. -/
noncomputable def largePrimePowerTailSet (n Y : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact (powerTailSet n Y A).filter fun a ↦
    ¬IsRough a (n - a) ∧ Y ≤ a.minFac

/-- Nonrough tail elements whose least prime factor is below `Y`. -/
noncomputable def smallPrimePowerTailSet (n Y : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact (powerTailSet n Y A).filter fun a ↦
    ¬IsRough a (n - a) ∧ a.minFac < Y

@[simp]
theorem mem_powerTailSet {n Y a : ℕ} {A : Finset ℕ} :
    a ∈ powerTailSet n Y A ↔ a ∈ A ∧ Y ≤ n - a := by
  classical
  simp [powerTailSet]

@[simp]
theorem mem_roughPowerTailSet {n Y a : ℕ} {A : Finset ℕ} :
    a ∈ roughPowerTailSet n Y A ↔
      a ∈ powerTailSet n Y A ∧ IsRough a (n - a) := by
  classical
  simp [roughPowerTailSet]

@[simp]
theorem mem_largePrimePowerTailSet {n Y a : ℕ} {A : Finset ℕ} :
    a ∈ largePrimePowerTailSet n Y A ↔
      a ∈ powerTailSet n Y A ∧
        ¬IsRough a (n - a) ∧ Y ≤ a.minFac := by
  classical
  simp [largePrimePowerTailSet]

@[simp]
theorem mem_smallPrimePowerTailSet {n Y a : ℕ} {A : Finset ℕ} :
    a ∈ smallPrimePowerTailSet n Y A ↔
      a ∈ powerTailSet n Y A ∧
        ¬IsRough a (n - a) ∧ a.minFac < Y := by
  classical
  simp [smallPrimePowerTailSet]

theorem powerTailSet_eq_threeClasses (n Y : ℕ) (A : Finset ℕ) :
    powerTailSet n Y A =
      roughPowerTailSet n Y A ∪
        (largePrimePowerTailSet n Y A ∪ smallPrimePowerTailSet n Y A) := by
  classical
  ext a
  by_cases hr : IsRough a (n - a)
  · simp [hr]
  · by_cases hY : Y ≤ a.minFac
    · simp [hr, hY]
    · have hlt : a.minFac < Y := lt_of_not_ge hY
      simp [hr, hY, hlt]

theorem threePowerTailClasses_pairwiseDisjoint (n Y : ℕ) (A : Finset ℕ) :
    Disjoint (roughPowerTailSet n Y A)
      (largePrimePowerTailSet n Y A ∪ smallPrimePowerTailSet n Y A) ∧
    Disjoint (largePrimePowerTailSet n Y A) (smallPrimePowerTailSet n Y A) := by
  classical
  constructor
  · rw [Finset.disjoint_left]
    intro a hra hu
    rcases Finset.mem_union.mp hu with hlarge | hsmall
    · exact (mem_largePrimePowerTailSet.mp hlarge).2.1
        (mem_roughPowerTailSet.mp hra).2
    · exact (mem_smallPrimePowerTailSet.mp hsmall).2.1
        (mem_roughPowerTailSet.mp hra).2
  · rw [Finset.disjoint_left]
    intro a hlarge hsmall
    exact (not_lt_of_ge (mem_largePrimePowerTailSet.mp hlarge).2.2)
      (mem_smallPrimePowerTailSet.mp hsmall).2.2

theorem powerTailWeightR_eq_threeClassSums (n Y : ℕ) (A : Finset ℕ) :
    powerTailWeightR n Y A =
      (∑ a ∈ roughPowerTailSet n Y A, 1 / ((n - a : ℕ) : ℝ)) +
      (∑ a ∈ largePrimePowerTailSet n Y A, 1 / ((n - a : ℕ) : ℝ)) +
      (∑ a ∈ smallPrimePowerTailSet n Y A, 1 / ((n - a : ℕ) : ℝ)) := by
  classical
  rw [powerTailWeightR]
  change (∑ a ∈ powerTailSet n Y A, 1 / ((n - a : ℕ) : ℝ)) = _
  rw [powerTailSet_eq_threeClasses, Finset.sum_union
    (threePowerTailClasses_pairwiseDisjoint n Y A).1,
    Finset.sum_union (threePowerTailClasses_pairwiseDisjoint n Y A).2]
  ring

theorem sub_injOn_powerTailSet {n Y : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) :
    Set.InjOn (n - ·) (powerTailSet n Y A : Set ℕ) := by
  intro a ha b hb hab
  have haA := (mem_powerTailSet.mp ha).1
  have hbA := (mem_powerTailSet.mp hb).1
  have ha_lt := (Finset.mem_Ico.mp (hA.1 haA)).2
  have hb_lt := (Finset.mem_Ico.mp (hA.1 hbA)).2
  change n - a = n - b at hab
  omega

theorem minFac_injOn_admissible {n : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) : Set.InjOn Nat.minFac A := by
  intro a ha b hb hab
  by_cases ha1 : a = 1
  · subst a
    have hminb : b.minFac = 1 := by simpa using hab.symm
    exact (Nat.minFac_eq_one_iff.mp hminb).symm
  by_cases hb1 : b = 1
  · subst b
    have hmina : a.minFac = 1 := by simpa using hab
    exact Nat.minFac_eq_one_iff.mp hmina
  by_contra hne
  have hcoprime : Nat.Coprime a b := hA.2 ha hb hne
  have hp : a.minFac.Prime := Nat.minFac_prime ha1
  have hnot : ¬Nat.Coprime a b := by
    apply Nat.Prime.not_coprime_iff_dvd.mpr
    refine ⟨a.minFac, hp, Nat.minFac_dvd a, ?_⟩
    rw [hab]
    exact Nat.minFac_dvd b
  exact hnot hcoprime

theorem minFac_le_distance_of_not_rough {n a : ℕ}
    (hnot : ¬IsRough a (n - a)) :
    a.minFac ≤ n - a := by
  exact le_of_not_gt fun hlt ↦ hnot (isRough_of_minFac_lt hlt)

theorem roughPowerTailSum_le_residual {n Y : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) :
    (∑ a ∈ roughPowerTailSet n Y A, 1 / ((n - a : ℕ) : ℝ)) ≤
      roughPowerResidualR n Y := by
  classical
  let S := roughPowerTailSet n Y A
  have hinj : Set.InjOn (n - ·) (S : Set ℕ) :=
    (sub_injOn_powerTailSet hA).mono (by
      intro a ha
      exact (mem_roughPowerTailSet.mp ha).1)
  have hsubset : S.image (n - ·) ⊆ roughPowerDistances n Y := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    have hdata := mem_roughPowerTailSet.mp ha
    have haA := (mem_powerTailSet.mp hdata.1).1
    have haI := Finset.mem_Ico.mp (hA.1 haA)
    apply mem_roughPowerDistances.mpr
    refine ⟨(mem_powerTailSet.mp hdata.1).2, ?_, ?_⟩
    · omega
    · simpa [Nat.sub_sub_self haI.2.le] using hdata.2
  calc
    (∑ a ∈ S, 1 / ((n - a : ℕ) : ℝ)) =
        ∑ d ∈ S.image (n - ·), 1 / (d : ℝ) := by
      rw [Finset.sum_image hinj]
    _ ≤ ∑ d ∈ roughPowerDistances n Y, 1 / (d : ℝ) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
        intro i hi hnot
        positivity)
    _ = roughPowerResidualR n Y := rfl

theorem largePrimePowerTailSum_le_primeSum {n Y : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) :
    (∑ a ∈ largePrimePowerTailSet n Y A,
        1 / ((n - a : ℕ) : ℝ)) ≤ powerTailPrimeSumR n Y := by
  classical
  let S := largePrimePowerTailSet n Y A
  have hinj : Set.InjOn Nat.minFac (S : Set ℕ) :=
    (minFac_injOn_admissible hA).mono (by
      intro a ha
      exact (mem_powerTailSet.mp (mem_largePrimePowerTailSet.mp ha).1).1)
  have hsubset : S.image Nat.minFac ⊆ n.primesBelow.filter (Y ≤ ·) := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    have hdata := mem_largePrimePowerTailSet.mp ha
    have haA := (mem_powerTailSet.mp hdata.1).1
    have haI := Finset.mem_Ico.mp (hA.1 haA)
    have ha1 : a ≠ 1 := by
      intro haeq
      exact hdata.2.1 (haeq ▸ one_isRough (n - a))
    rw [Finset.mem_filter, Nat.mem_primesBelow]
    exact ⟨⟨(Nat.minFac_le haI.1).trans_lt haI.2, Nat.minFac_prime ha1⟩, hdata.2.2⟩
  have hterm : ∀ a ∈ S,
      1 / ((n - a : ℕ) : ℝ) ≤ 1 / (a.minFac : ℝ) := by
    intro a ha
    have hdata := mem_largePrimePowerTailSet.mp ha
    have ha1 : a ≠ 1 := by
      intro haeq
      exact hdata.2.1 (haeq ▸ one_isRough (n - a))
    have hp : 0 < a.minFac := (Nat.minFac_prime ha1).pos
    exact one_div_le_one_div_of_le (by exact_mod_cast hp)
      (by exact_mod_cast minFac_le_distance_of_not_rough hdata.2.1)
  calc
    (∑ a ∈ S, 1 / ((n - a : ℕ) : ℝ)) ≤
        ∑ a ∈ S, 1 / (a.minFac : ℝ) := Finset.sum_le_sum hterm
    _ = ∑ p ∈ S.image Nat.minFac, 1 / (p : ℝ) := by
      rw [Finset.sum_image hinj]
    _ ≤ ∑ p ∈ n.primesBelow.filter (Y ≤ ·), 1 / (p : ℝ) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
        intro i hi hnot
        positivity)
    _ = powerTailPrimeSumR n Y := rfl

theorem smallPrimePowerTailSum_le {n Y : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) (hY : 0 < Y) :
    (∑ a ∈ smallPrimePowerTailSet n Y A,
        1 / ((n - a : ℕ) : ℝ)) ≤
      ((Y.primesBelow.card : ℕ) : ℝ) / Y := by
  classical
  let S := smallPrimePowerTailSet n Y A
  have hinj : Set.InjOn Nat.minFac (S : Set ℕ) :=
    (minFac_injOn_admissible hA).mono (by
      intro a ha
      exact (mem_powerTailSet.mp (mem_smallPrimePowerTailSet.mp ha).1).1)
  have hsubset : S.image Nat.minFac ⊆ Y.primesBelow := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    have hdata := mem_smallPrimePowerTailSet.mp ha
    have ha1 : a ≠ 1 := by
      intro haeq
      exact hdata.2.1 (haeq ▸ one_isRough (n - a))
    exact Nat.mem_primesBelow.mpr ⟨hdata.2.2, Nat.minFac_prime ha1⟩
  have hcard : S.card ≤ Y.primesBelow.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsubset
  have hterm : ∀ a ∈ S,
      1 / ((n - a : ℕ) : ℝ) ≤ 1 / (Y : ℝ) := by
    intro a ha
    have hcut := (mem_powerTailSet.mp (mem_smallPrimePowerTailSet.mp ha).1).2
    exact one_div_le_one_div_of_le (by exact_mod_cast hY) (by exact_mod_cast hcut)
  calc
    (∑ a ∈ S, 1 / ((n - a : ℕ) : ℝ)) ≤
        ∑ _a ∈ S, 1 / (Y : ℝ) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (1 / (Y : ℝ)) := by simp
    _ ≤ (Y.primesBelow.card : ℝ) * (1 / (Y : ℝ)) := by
      gcongr
    _ = ((Y.primesBelow.card : ℕ) : ℝ) / Y := by ring

/-- Exact natural-cutoff prime assignment.  Only the shifted-rough residual
remains to be estimated analytically. -/
theorem powerTailWeightR_le_primeSum_add_small_add_residual
    {n Y : ℕ} {A : Finset ℕ} (hA : Admissible n A) (hY : 0 < Y) :
    powerTailWeightR n Y A ≤
      powerTailPrimeSumR n Y +
        ((Y.primesBelow.card : ℕ) : ℝ) / Y + roughPowerResidualR n Y := by
  rw [powerTailWeightR_eq_threeClassSums]
  linarith [roughPowerTailSum_le_residual (n := n) (Y := Y) (A := A) hA,
    largePrimePowerTailSum_le_primeSum (n := n) (Y := Y) (A := A) hA,
    smallPrimePowerTailSum_le (n := n) (Y := Y) (A := A) hA hY]

theorem primesBelow_card_div_self_le_one {Y : ℕ} (hY : 0 < Y) :
    ((Y.primesBelow.card : ℕ) : ℝ) / Y ≤ 1 := by
  have hcard : Y.primesBelow.card ≤ Y := by
    rw [Nat.primesBelow]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range Y)
  rw [div_le_one (by exact_mod_cast hY)]
  exact_mod_cast hcard

/-- The interval form of the paper's sifted set.  `m ≡ b (mod p)` is
equivalent to `p ∣ b-m` in `ℤ`, and avoids the ambiguity of truncated
natural-number subtraction.  `Ioc x (x+L)` has exactly `L` integers. -/
noncomputable def crudeSiftedInterval (b x L z : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc x (x + L)).filter fun m ↦
    ∀ p : ℕ, p.Prime → p ≤ z → ¬Nat.ModEq p b m

/-- Rough distances in one dyadic block `[D,2D)`. -/
noncomputable def roughDistanceBlock (n D : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico D (min (2 * D) n)).filter fun d ↦ IsRough (n - d) d

@[simp]
theorem mem_roughDistanceBlock {n D d : ℕ} :
    d ∈ roughDistanceBlock n D ↔
      D ≤ d ∧ d < 2 * D ∧ d < n ∧ IsRough (n - d) d := by
  classical
  simp [roughDistanceBlock, and_assoc]

/-- A positive interval start that uniformly contains all shifted values from
a dyadic distance block in an interval of length `2D`. -/
def roughIntervalStart (n D : ℕ) : ℕ :=
  max 1 (n - 2 * D)

theorem roughIntervalStart_pos (n D : ℕ) : 0 < roughIntervalStart n D := by
  simp [roughIntervalStart]

/-- The map `d ↦ n-d` embeds a rough distance block in the sifted interval
used by the Selberg sieve. -/
theorem roughDistanceBlock_image_subset_sifted {n D : ℕ} (hD : 1 < D) :
    (roughDistanceBlock n D).image (n - ·) ⊆
      @Finset.filter ℕ
        (fun m ↦ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (D : ℝ) ^ (1 / 2 : ℝ) → ¬p ∣ m)
        (Classical.decPred _)
        (Finset.Icc (roughIntervalStart n D) (roughIntervalStart n D + 2 * D)) := by
  classical
  intro m hm
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
  have hd_data := mem_roughDistanceBlock.mp hd
  have hmpos : 0 < n - d := Nat.sub_pos_of_lt hd_data.2.2.1
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · constructor
    · rw [roughIntervalStart, max_le_iff]
      constructor
      · omega
      · omega
    · rw [roughIntervalStart]
      exact le_trans (Nat.sub_le n d) (by omega)
  · intro p hp hpD hpm
    have hsqrt_le : (D : ℝ) ^ (1 / 2 : ℝ) ≤ D := by
      have hDreal : (1 : ℝ) ≤ D := by exact_mod_cast hD.le
      exact Real.rpow_le_self_of_one_le hDreal (by norm_num)
    have hp_le_d : p ≤ d := by
      have hp_le_D_real : (p : ℝ) ≤ D := hpD.trans hsqrt_le
      have hp_le_D : p ≤ D := by exact_mod_cast hp_le_D_real
      exact hp_le_D.trans hd_data.1
    rcases hd_data.2.2.2 with hm_one | hrough
    · exact hp.not_dvd_one (hm_one ▸ hpm)
    · exact (not_lt_of_ge hp_le_d) (hrough p hp hpm)

/-- The complementation map is injective on every distance block. -/
theorem sub_injOn_roughDistanceBlock (n D : ℕ) :
    Set.InjOn (n - ·) (roughDistanceBlock n D : Set ℕ) := by
  intro d₁ hd₁ d₂ hd₂ heq
  have h₁ := (mem_roughDistanceBlock.mp hd₁).2.2.1
  have h₂ := (mem_roughDistanceBlock.mp hd₂).2.2.1
  change n - d₁ = n - d₂ at heq
  omega

/-- Explicit Selberg-sieve bound for one dyadic rough-distance block. -/
theorem roughDistanceBlock_card_le_sieve {n D : ℕ} (hD : 1 < D) :
    ((roughDistanceBlock n D).card : ℝ) ≤
      4 * D / Real.log ((D : ℝ) ^ (1 / 2 : ℝ)) +
        5 * (D : ℝ) ^ (1 / 2 : ℝ) *
          (1 + Real.log ((D : ℝ) ^ (1 / 2 : ℝ))) ^ 3 := by
  let x : ℝ := roughIntervalStart n D
  let y : ℝ := 2 * D
  let z : ℝ := (D : ℝ) ^ (1 / 2 : ℝ)
  have hx : 0 < x := by
    dsimp [x]
    exact_mod_cast roughIntervalStart_pos n D
  have hy : 0 < y := by
    positivity
  have hz : 1 < z := by
    exact Real.one_lt_rpow (by exact_mod_cast hD) (by norm_num)
  have hcard_image :
      (roughDistanceBlock n D).card =
        ((roughDistanceBlock n D).image (n - ·)).card := by
    exact (Finset.card_image_of_injOn (sub_injOn_roughDistanceBlock n D)).symm
  have hsubset := roughDistanceBlock_image_subset_sifted (n := n) hD
  have hcard_le :
      ((roughDistanceBlock n D).card : ℝ) ≤
        BoundingSieve.siftedSum
          (s := (BrunTitchmarsh.primeInterSieve x y z hz.le).toBoundingSieve) := by
    rw [BrunTitchmarsh.siftedSum_eq_card x y z hz.le]
    rw [hcard_image]
    exact_mod_cast Finset.card_le_card (by
      have hfloor :
          Nat.floor ((roughIntervalStart n D : ℝ) + (2 * D : ℝ)) =
            roughIntervalStart n D + 2 * D := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
          (Nat.floor_natCast (roughIntervalStart n D + 2 * D))
      simpa [x, y, z, hfloor] using hsubset)
  calc
    ((roughDistanceBlock n D).card : ℝ) ≤
        BoundingSieve.siftedSum
          (s := (BrunTitchmarsh.primeInterSieve x y z hz.le).toBoundingSieve) := hcard_le
    _ ≤ 2 * y / Real.log z + 5 * z * (1 + Real.log z) ^ 3 :=
      BrunTitchmarsh.siftedSum_le x y z hx hy hz
    _ = 4 * D / Real.log ((D : ℝ) ^ (1 / 2 : ℝ)) +
        5 * (D : ℝ) ^ (1 / 2 : ℝ) *
          (1 + Real.log ((D : ℝ) ^ (1 / 2 : ℝ))) ^ 3 := by
      simp [y, z]
      ring

theorem roughDistanceBlock_subset_crudeSiftedInterval {n D : ℕ}
    (hD : 1 < D) :
    roughDistanceBlock n D ⊆ crudeSiftedInterval n (D - 1) D D := by
  classical
  intro d hd
  have hdata := mem_roughDistanceBlock.mp hd
  rw [crudeSiftedInterval, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · omega
  · intro p hp hpD hmod
    have hpdiv : p ∣ n - d := by
      exact (Nat.modEq_iff_dvd' hdata.2.2.1.le).mp hmod.symm
    rcases hdata.2.2.2 with hone | hrough
    · exact hp.not_dvd_one (hone ▸ hpdiv)
    · exact (not_lt_of_ge (hpD.trans hdata.1)) (hrough p hp hpdiv)

/-- One dyadic rough block in the exact absolute-constant form inherited from
`lem:crude-interval-sieve`. -/
theorem roughDistanceBlock_card_le_absolute {C : ℝ}
    (hC : ∀ (b x L z : ℕ), 2 ≤ L → 2 ≤ z → z ≤ L →
      ((crudeSiftedInterval b x L z).card : ℝ) ≤
        C * ((L : ℝ) / Real.log z))
    {n D : ℕ} (hD : 2 ≤ D) :
    ((roughDistanceBlock n D).card : ℝ) ≤
      C * ((D : ℝ) / Real.log D) := by
  have hsub := roughDistanceBlock_subset_crudeSiftedInterval (n := n) hD
  calc
    ((roughDistanceBlock n D).card : ℝ) ≤
        ((crudeSiftedInterval n (D - 1) D D).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ C * ((D : ℝ) / Real.log D) := hC n (D - 1) D D hD hD le_rfl

theorem roughDistanceBlock_sum_le_absolute {C : ℝ}
    (hC : ∀ (b x L z : ℕ), 2 ≤ L → 2 ≤ z → z ≤ L →
      ((crudeSiftedInterval b x L z).card : ℝ) ≤
        C * ((L : ℝ) / Real.log z))
    {n D : ℕ} (hD : 2 ≤ D) :
    (∑ d ∈ roughDistanceBlock n D, 1 / (d : ℝ)) ≤
      C / Real.log D := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hD)
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD)
  have hterm : ∀ d ∈ roughDistanceBlock n D,
      1 / (d : ℝ) ≤ 1 / (D : ℝ) := by
    intro d hd
    exact one_div_le_one_div_of_le hDR (by
      exact_mod_cast (mem_roughDistanceBlock.mp hd).1)
  calc
    (∑ d ∈ roughDistanceBlock n D, 1 / (d : ℝ)) ≤
        ∑ _d ∈ roughDistanceBlock n D, 1 / (D : ℝ) :=
      Finset.sum_le_sum hterm
    _ = ((roughDistanceBlock n D).card : ℝ) * (1 / (D : ℝ)) := by simp
    _ ≤ (C * ((D : ℝ) / Real.log D)) * (1 / (D : ℝ)) := by
      gcongr
      exact roughDistanceBlock_card_le_absolute hC hD
    _ = C / Real.log D := by field_simp

/-- Union of the dyadic rough-distance blocks with exponents from `k` onward. -/
noncomputable def roughDyadicCover (n k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc k (Nat.log 2 n)).biUnion fun j ↦
    roughDistanceBlock n (2 ^ j)

theorem roughDistanceBlocks_pairwiseDisjoint (n : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ)
      (fun j ↦ roughDistanceBlock n (2 ^ j)) := by
  intro i hi j hj hij
  change Disjoint (roughDistanceBlock n (2 ^ i))
    (roughDistanceBlock n (2 ^ j))
  rw [Finset.disjoint_left]
  intro d hdi hdj
  have hiD := mem_roughDistanceBlock.mp hdi
  have hjD := mem_roughDistanceBlock.mp hdj
  rcases lt_or_gt_of_ne hij with hijlt | hjilt
  · have hp : 2 ^ (i + 1) ≤ 2 ^ j :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have heq : 2 * 2 ^ i = 2 ^ (i + 1) := by simp [pow_succ, Nat.mul_comm]
    omega
  · have hp : 2 ^ (j + 1) ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have heq : 2 * 2 ^ j = 2 ^ (j + 1) := by simp [pow_succ, Nat.mul_comm]
    omega

theorem roughPowerDistances_subset_dyadicCover {n k : ℕ} :
    roughPowerDistances n (2 ^ k) ⊆ roughDyadicCover n k := by
  classical
  intro d hd
  have hdata := mem_roughPowerDistances.mp hd
  let j := Nat.log 2 d
  have hdpos : d ≠ 0 := by
    have : 0 < 2 ^ k := Nat.pow_pos (by omega : 0 < 2)
    omega
  have hjlower : k ≤ j := by
    rw [← Nat.log_pow (by omega : 1 < 2) k]
    exact Nat.log_mono_right hdata.1
  have hjupper : j ≤ Nat.log 2 n :=
    Nat.log_mono_right hdata.2.1.le
  rw [roughDyadicCover, Finset.mem_biUnion]
  refine ⟨j, Finset.mem_Icc.mpr ⟨hjlower, hjupper⟩, ?_⟩
  apply mem_roughDistanceBlock.mpr
  refine ⟨Nat.pow_log_le_self 2 hdpos, ?_, hdata.2.1, hdata.2.2⟩
  have hu := Nat.lt_pow_succ_log_self (by omega : 1 < 2) d
  simpa [j, pow_succ, Nat.mul_comm] using hu

theorem roughDyadicCover_sum_eq (n k : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ roughDyadicCover n k, f d) =
      ∑ j ∈ Finset.Icc k (Nat.log 2 n),
        ∑ d ∈ roughDistanceBlock n (2 ^ j), f d := by
  classical
  apply Finset.sum_biUnion
  intro i hi j hj hij
  exact roughDistanceBlocks_pairwiseDisjoint n
    (Set.mem_univ i) (Set.mem_univ j) hij

/-- Dyadic residual estimate in a form tailored to the fixed-power cutoff
`Y=2^k`. -/
theorem roughPowerResidual_dyadic_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (b x L z : ℕ), 2 ≤ L → 2 ≤ z → z ≤ L →
      ((crudeSiftedInterval b x L z).card : ℝ) ≤
        C * ((L : ℝ) / Real.log z))
    {n k : ℕ} (hk : 1 ≤ k) :
    roughPowerResidualR n (2 ^ k) ≤
      ((Nat.log 2 n + 1 : ℕ) : ℝ) *
        (C / ((k : ℝ) * Real.log 2)) := by
  classical
  have hsub := roughPowerDistances_subset_dyadicCover (n := n) (k := k)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  calc
    roughPowerResidualR n (2 ^ k) ≤
        ∑ d ∈ roughDyadicCover n k, 1 / (d : ℝ) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro i hi hnot
        positivity)
    _ = ∑ j ∈ Finset.Icc k (Nat.log 2 n),
        ∑ d ∈ roughDistanceBlock n (2 ^ j), 1 / (d : ℝ) :=
      roughDyadicCover_sum_eq n k _
    _ ≤ ∑ _j ∈ Finset.Icc k (Nat.log 2 n),
        C / ((k : ℝ) * Real.log 2) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk := (Finset.mem_Icc.mp hj).1
      have hj1 : 1 ≤ j := hk.trans hjk
      have hpow2 : 2 ≤ 2 ^ j := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hj1
      have hblock := roughDistanceBlock_sum_le_absolute hC
        (n := n) hpow2
      rw [show (((2 ^ j : ℕ) : ℝ)) = (2 : ℝ) ^ j by norm_num,
        Real.log_pow] at hblock
      have hdenpos : 0 < (k : ℝ) * Real.log 2 := mul_pos (by exact_mod_cast hk) hlog2
      have hdenle : (k : ℝ) * Real.log 2 ≤ (j : ℝ) * Real.log 2 := by
        gcongr
      exact hblock.trans (div_le_div_of_nonneg_left hC0 hdenpos hdenle)
    _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) *
        (C / ((k : ℝ) * Real.log 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _
        (div_nonneg hC0 (mul_nonneg (Nat.cast_nonneg k) hlog2.le))
      have hcard : (Finset.Icc k (Nat.log 2 n)).card ≤ Nat.log 2 n + 1 := by
        calc
          (Finset.Icc k (Nat.log 2 n)).card ≤
              (Finset.range (Nat.log 2 n + 1)).card := by
            apply Finset.card_le_card
            intro j hj
            simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
            omega
          _ = Nat.log 2 n + 1 := by simp
      exact_mod_cast hcard

/-! ## A uniform crude interval sieve -/

/-- A positive translation-reflection center.  Adding a multiple of `z!`
preserves every residue class modulo a prime at most `z`. -/
def crudeTransportCenter (b x L z : ℕ) : ℕ :=
  b + (x + L + 1) * z.factorial

/-- Left endpoint after the residue-preserving translation and reflection. -/
def crudeTransportStart (b x L z : ℕ) : ℕ :=
  crudeTransportCenter b x L z - (x + L)

theorem crudeTransportCenter_gt_endpoint (b x L z : ℕ) :
    x + L < crudeTransportCenter b x L z := by
  have hmul : x + L + 1 ≤ (x + L + 1) * z.factorial :=
    Nat.le_mul_of_pos_right _ (Nat.factorial_pos z)
  unfold crudeTransportCenter
  omega

theorem crudeTransportStart_pos (b x L z : ℕ) :
    0 < crudeTransportStart b x L z := by
  have hc := crudeTransportCenter_gt_endpoint b x L z
  unfold crudeTransportStart
  exact Nat.sub_pos_of_lt hc

/-- Translation and reflection reduce an arbitrary forbidden residue class
to the zero residue class used by the library's Selberg sieve. -/
theorem crudeSiftedInterval_image_subset {b x L z : ℕ} {w : ℝ}
    (hwz : w ≤ z) :
    (crudeSiftedInterval b x L z).image
        (crudeTransportCenter b x L z - ·) ⊆
      @Finset.filter ℕ
        (fun t ↦ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ w → ¬p ∣ t)
        (Classical.decPred _)
        (Finset.Icc (crudeTransportStart b x L z)
          (crudeTransportStart b x L z + L)) := by
  classical
  intro t ht
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht
  have hmdata := Finset.mem_filter.mp hm
  have hmI := Finset.mem_Ioc.mp hmdata.1
  have hcenter := crudeTransportCenter_gt_endpoint b x L z
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · constructor
    · unfold crudeTransportStart
      omega
    · unfold crudeTransportStart
      omega
  · intro p hp hpw hpt
    have hpzR : (p : ℝ) ≤ z := hpw.trans hwz
    have hpz : p ≤ z := by exact_mod_cast hpzR
    have hpdivfac : p ∣ z.factorial := Nat.dvd_factorial hp.pos hpz
    have hfacmod : Nat.ModEq p z.factorial 0 :=
      Nat.modEq_zero_iff_dvd.mpr hpdivfac
    have hmulmod : Nat.ModEq p ((x + L + 1) * z.factorial) 0 := by
      simpa using (Nat.ModEq.refl (x + L + 1)).mul hfacmod
    have hcenterb : Nat.ModEq p (crudeTransportCenter b x L z) b := by
      simpa [crudeTransportCenter] using hmulmod.add_left b
    have hmcenter : m ≡ crudeTransportCenter b x L z [MOD p] := by
      rw [Nat.modEq_iff_dvd' (by omega)]
      exact hpt
    exact hmdata.2 p hp hpz (hcenterb.symm.trans hmcenter.symm)

theorem sub_injOn_crudeSiftedInterval (b x L z : ℕ) :
    Set.InjOn (crudeTransportCenter b x L z - ·)
      (crudeSiftedInterval b x L z : Set ℕ) := by
  classical
  intro m₁ hm₁ m₂ hm₂ heq
  have h₁ : m₁ ∈ crudeSiftedInterval b x L z := hm₁
  have h₂ : m₂ ∈ crudeSiftedInterval b x L z := hm₂
  rw [crudeSiftedInterval, Finset.mem_filter, Finset.mem_Ioc] at h₁ h₂
  have hend := crudeTransportCenter_gt_endpoint b x L z
  have hc₁ : m₁ < crudeTransportCenter b x L z := h₁.1.2.trans_lt hend
  have hc₂ : m₂ < crudeTransportCenter b x L z := h₂.1.2.trans_lt hend
  change crudeTransportCenter b x L z - m₁ =
    crudeTransportCenter b x L z - m₂ at heq
  omega

/-- Exact Selberg majorant for every interval and every smaller real sifting
parameter `w`.  The paper-facing absolute-constant form is derived below. -/
theorem crudeSiftedInterval_card_le_selberg {b x L z : ℕ} {w : ℝ}
    (hL : 0 < L) (hw : 1 < w) (hwz : w ≤ z) :
    ((crudeSiftedInterval b x L z).card : ℝ) ≤
      2 * L / Real.log w + 5 * w * (1 + Real.log w) ^ 3 := by
  let s : ℝ := crudeTransportStart b x L z
  have hs : 0 < s := by
    dsimp [s]
    exact_mod_cast crudeTransportStart_pos b x L z
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hcard_image :
      (crudeSiftedInterval b x L z).card =
        ((crudeSiftedInterval b x L z).image
          (crudeTransportCenter b x L z - ·)).card := by
    exact (Finset.card_image_of_injOn
      (sub_injOn_crudeSiftedInterval b x L z)).symm
  have hsubset := crudeSiftedInterval_image_subset (b := b) (x := x)
    (L := L) (z := z) hwz
  have hcard_le :
      ((crudeSiftedInterval b x L z).card : ℝ) ≤
        BoundingSieve.siftedSum
          (s := (BrunTitchmarsh.primeInterSieve s L w hw.le).toBoundingSieve) := by
    rw [BrunTitchmarsh.siftedSum_eq_card s L w hw.le]
    rw [hcard_image]
    exact_mod_cast Finset.card_le_card (by
      have hfloor :
          Nat.floor ((crudeTransportStart b x L z : ℝ) + (L : ℝ)) =
            crudeTransportStart b x L z + L := by
        simpa only [Nat.cast_add] using
          (Nat.floor_natCast (crudeTransportStart b x L z + L))
      simpa [s, hfloor] using hsubset)
  exact hcard_le.trans
    (BrunTitchmarsh.siftedSum_le s L w hs hLR hw)

/-- A uniform two-term estimate with the auxiliary sifting range eliminated.
The exponent `1/4` is deliberately inessential; it makes the Selberg
remainder uniformly lower order while retaining a fixed fraction of
`log z`. -/
theorem crudeSiftedInterval_card_le_twoTerm {b x L z : ℕ}
    (hL : 2 ≤ L) (hz : 2 ≤ z) (hzL : z ≤ L) :
    ((crudeSiftedInterval b x L z).card : ℝ) ≤
      8 * L / Real.log z +
        5 * (L : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log L) ^ 3 := by
  have hLR : (1 : ℝ) < L := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hL)
  have hzR : (1 : ℝ) < z := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hz)
  have hzLR : (z : ℝ) ≤ L := by exact_mod_cast hzL
  have hpow : (1 : ℝ) < (L : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_lt_rpow hLR (by norm_num)
  by_cases hsmall : (z : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ)
  · have hsieve := crudeSiftedInterval_card_le_selberg
      (b := b) (x := x) (L := L) (z := z) (w := (z : ℝ))
      (by omega) hzR (by exact_mod_cast le_rfl)
    calc
      ((crudeSiftedInterval b x L z).card : ℝ) ≤
          2 * L / Real.log z + 5 * (z : ℝ) * (1 + Real.log z) ^ 3 := hsieve
      _ ≤ 8 * L / Real.log z +
          5 * (L : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log L) ^ 3 := by
        have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos hzR
        have hlogmono : Real.log (z : ℝ) ≤ Real.log (L : ℝ) :=
          Real.log_le_log (by positivity) hzLR
        have hbasez : 0 ≤ 1 + Real.log (z : ℝ) := by positivity
        have hbaseL : 0 ≤ 1 + Real.log (L : ℝ) := by positivity
        have hmain : 2 * (L : ℝ) / Real.log z ≤
            8 * L / Real.log z := by
          have hq : 0 ≤ (L : ℝ) / Real.log z :=
            div_nonneg (by positivity) hlogz.le
          rw [show 2 * (L : ℝ) / Real.log z = 2 * (L / Real.log z) by ring,
            show 8 * (L : ℝ) / Real.log z = 8 * (L / Real.log z) by ring]
          nlinarith
        have herr : 5 * (z : ℝ) * (1 + Real.log z) ^ 3 ≤
            5 * (L : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log L) ^ 3 := by
          gcongr
        exact add_le_add hmain herr
  · have hpowz : (L : ℝ) ^ (1 / 4 : ℝ) ≤ z :=
      le_of_not_ge hsmall
    have hsieve := crudeSiftedInterval_card_le_selberg
      (b := b) (x := x) (L := L) (z := z)
      (w := (L : ℝ) ^ (1 / 4 : ℝ)) (by omega) hpow hpowz
    have hlogpow :
        Real.log ((L : ℝ) ^ (1 / 4 : ℝ)) =
          (1 / 4 : ℝ) * Real.log L := Real.log_rpow (by positivity) (1 / 4 : ℝ)
    have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos hLR
    have hlogmono : Real.log (z : ℝ) ≤ Real.log (L : ℝ) :=
      Real.log_le_log (by positivity) hzLR
    calc
      ((crudeSiftedInterval b x L z).card : ℝ) ≤
          2 * L / Real.log ((L : ℝ) ^ (1 / 4 : ℝ)) +
            5 * (L : ℝ) ^ (1 / 4 : ℝ) *
              (1 + Real.log ((L : ℝ) ^ (1 / 4 : ℝ))) ^ 3 := hsieve
      _ ≤ 8 * L / Real.log z +
          5 * (L : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log L) ^ 3 := by
        rw [hlogpow]
        have hmain : 2 * (L : ℝ) / ((1 / 4 : ℝ) * Real.log L) ≤
            8 * L / Real.log z := by
          have heq : 2 * (L : ℝ) / ((1 / 4 : ℝ) * Real.log L) =
              8 * L / Real.log L := by
            field_simp [hlogL.ne']
            ring
          rw [heq]
          exact div_le_div_of_nonneg_left (by positivity)
            (Real.log_pos hzR) hlogmono
        have hbaseQuarter : 0 ≤ 1 + (1 / 4 : ℝ) * Real.log L := by positivity
        have hbaseL : 0 ≤ 1 + Real.log L := by positivity
        have hpowbase :
            (1 + (1 / 4 : ℝ) * Real.log L) ^ 3 ≤
              (1 + Real.log L) ^ 3 := by
          exact pow_le_pow_left₀ hbaseQuarter (by nlinarith) 3
        have herr :
            5 * (L : ℝ) ^ (1 / 4 : ℝ) *
                (1 + (1 / 4 : ℝ) * Real.log L) ^ 3 ≤
              5 * (L : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log L) ^ 3 :=
          mul_le_mul_of_nonneg_left hpowbase
            (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg L) _))
        exact add_le_add hmain herr

theorem crudeQuarterError_isBigOReal :
    (fun x : ℝ ↦ x ^ (1 / 4 : ℝ) * (1 + Real.log x) ^ 3) =O[atTop]
      (fun x : ℝ ↦ x / Real.log x) := by
  calc
    _ =O[atTop] (fun x : ℝ ↦ x ^ (1 / 4 : ℝ) * (Real.log x) ^ 3) := by
      apply IsBigO.mul (isBigO_refl ..)
        (Real.isLittleO_const_log_atTop.isBigO.add (isBigO_refl ..) |>.pow _)
    _ =O[atTop] _ := by
      convert BrunTitchmarsh.rpow_mul_rpow_log_isBigO_id_div_log 3
        (show (1 / 4 : ℝ) < 1 by norm_num) using 1
      all_goals norm_num

theorem crudeQuarterError_isBigONat :
    (fun L : ℕ ↦ (L : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log L) ^ 3) =O[atTop]
      (fun L : ℕ ↦ (L : ℝ) / Real.log L) := by
  simpa using crudeQuarterError_isBigOReal.natCast

/-- **Crude interval upper-bound sieve** (`lem:crude-interval-sieve`).

There is one absolute constant, independent of the interval, forbidden
residue and sifting endpoint, for every `2 ≤ z ≤ L`.  Thus the paper's
`≪ L / log z` has no hidden project assumption. -/
theorem exists_crudeIntervalSieve_absoluteConstant :
    ∃ C : ℝ, 0 < C ∧ ∀ (b x L z : ℕ),
      2 ≤ L → 2 ≤ z → z ≤ L →
        ((crudeSiftedInterval b x L z).card : ℝ) ≤
          C * ((L : ℝ) / Real.log z) := by
  classical
  obtain ⟨c, hcpos, hc⟩ := crudeQuarterError_isBigONat.exists_pos
  have hev := hc.bound
  rw [Filter.eventually_atTop] at hev
  obtain ⟨L₀, hL₀⟩ := hev
  let M : ℕ := max 2 L₀
  refine ⟨8 + 5 * c + M, by positivity, ?_⟩
  intro b x L z hL hz hzL
  have hzR : (1 : ℝ) < z := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hz)
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos hzR
  have hqz : 0 ≤ (L : ℝ) / Real.log z := div_nonneg (by positivity) hlogz.le
  by_cases hML : M ≤ L
  · have hL₀L : L₀ ≤ L := (le_max_right 2 L₀).trans hML
    have herrNorm := hL₀ L hL₀L
    have hLR : (1 : ℝ) < L := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hL)
    have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos hLR
    have herrNonneg :
        0 ≤ (L : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log L) ^ 3 := by
      positivity
    have hqL : 0 ≤ (L : ℝ) / Real.log L :=
      div_nonneg (by positivity) hlogL.le
    have herr :
        (L : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log L) ^ 3 ≤
          c * ((L : ℝ) / Real.log L) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg herrNonneg, abs_of_nonneg hqL]
        using herrNorm
    have hlogmono : Real.log (z : ℝ) ≤ Real.log (L : ℝ) := by
      exact Real.log_le_log (by positivity) (by exact_mod_cast hzL)
    have hqcomp : (L : ℝ) / Real.log L ≤ (L : ℝ) / Real.log z :=
      div_le_div_of_nonneg_left (by positivity) hlogz hlogmono
    have htwo := crudeSiftedInterval_card_le_twoTerm
      (b := b) (x := x) hL hz hzL
    have hmain :
        8 * (L : ℝ) / Real.log z +
            5 * (L : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log L) ^ 3 ≤
          (8 + 5 * c) * ((L : ℝ) / Real.log z) := by
      have hcerr :
          (L : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log L) ^ 3 ≤
            c * ((L : ℝ) / Real.log z) := herr.trans (mul_le_mul_of_nonneg_left hqcomp hcpos.le)
      rw [show 8 * (L : ℝ) / Real.log z = 8 * (L / Real.log z) by ring]
      nlinarith
    exact htwo.trans (hmain.trans (by
      apply mul_le_mul_of_nonneg_right _ hqz
      exact le_add_of_nonneg_right (Nat.cast_nonneg M)))
  · have hcardNat : (crudeSiftedInterval b x L z).card ≤ L := by
      calc
        (crudeSiftedInterval b x L z).card ≤ (Finset.Ioc x (x + L)).card := by
          apply Finset.card_le_card
          intro m hm
          exact (Finset.mem_filter.mp hm).1
        _ = L := by simp
    have hLM : L < M := lt_of_not_ge hML
    have hzM : (z : ℝ) ≤ M := by exact_mod_cast hzL.trans hLM.le
    have hlogzM : Real.log (z : ℝ) ≤ M :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hLle : (L : ℝ) ≤ (M : ℝ) * ((L : ℝ) / Real.log z) := by
      rw [show (M : ℝ) * ((L : ℝ) / Real.log z) =
        ((M : ℝ) * L) / Real.log z by ring]
      rw [le_div_iff₀ hlogz]
      nlinarith [mul_le_mul_of_nonneg_left hlogzM (Nat.cast_nonneg L)]
    calc
      ((crudeSiftedInterval b x L z).card : ℝ) ≤ L := by exact_mod_cast hcardNat
      _ ≤ (M : ℝ) * ((L : ℝ) / Real.log z) := hLle
      _ ≤ (8 + 5 * c + M) * ((L : ℝ) / Real.log z) := by
        apply mul_le_mul_of_nonneg_right _ hqz
        nlinarith [hcpos.le]

theorem roughCount_eq_crudeSiftedInterval_card (x y : ℕ) :
    roughCount x y = (crudeSiftedInterval 0 0 x y).card := by
  classical
  rw [roughCount]
  congr 1
  ext m
  rw [Finset.mem_filter, Finset.mem_Icc, crudeSiftedInterval,
    Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · intro hm
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro p hp hpy hmod
    have hpd : p ∣ m := Nat.modEq_zero_iff_dvd.mp hmod.symm
    rcases hm.2 with hm1 | hrough
    · exact hp.not_dvd_one (hm1 ▸ hpd)
    · exact (not_lt_of_ge hpy) (hrough p hp hpd)
  · intro hm
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_cases hm1 : m = 1
    · exact Or.inl hm1
    · right
      intro p hp hpd
      exact lt_of_not_ge fun hpy ↦ hm.2 p hp hpy
        (Nat.modEq_zero_iff_dvd.mpr hpd).symm

/-- The global rough-number upper bound (`lem:rough`, part (ii)), derived
directly from the unconditional crude interval sieve. -/
theorem exists_roughCount_globalUpperConstant :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℕ), 2 ≤ y →
      (roughCount x y : ℝ) ≤ C * ((x : ℝ) / Real.log y) + 1 := by
  classical
  obtain ⟨C, hCpos, hC⟩ := exists_crudeIntervalSieve_absoluteConstant
  refine ⟨C, hCpos, ?_⟩
  intro x y hy
  by_cases hyx : y ≤ x
  · rw [roughCount_eq_crudeSiftedInterval_card]
    exact (hC 0 0 x y (hy.trans hyx) hy hyx).trans
      (le_add_of_nonneg_right zero_le_one)
  · have hrough_le_one : roughCount x y ≤ 1 := by
      rw [roughCount]
      apply Finset.card_le_one.mpr
      intro a ha b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
      by_contra hab
      by_cases ha1 : a = 1
      · subst a
        have hb_le_y : b ≤ y := hb.1.2.trans (le_of_not_ge hyx)
        have hb_ne_one : b ≠ 1 := by omega
        have hp := Nat.minFac_prime hb_ne_one
        have hp_le_b := Nat.minFac_le hb.1.1
        have hp_le_y := hp_le_b.trans hb_le_y
        rcases hb.2 with hb_one | hbrough
        · exact hb_ne_one hb_one
        · exact (not_lt_of_ge hp_le_y) (hbrough b.minFac hp (Nat.minFac_dvd b))
      · have ha_le_y : a ≤ y := ha.1.2.trans (le_of_not_ge hyx)
        have hp := Nat.minFac_prime ha1
        have hp_le_y := (Nat.minFac_le ha.1.1).trans ha_le_y
        rcases ha.2 with ha_one | harough
        · exact ha1 ha_one
        · exact (not_lt_of_ge hp_le_y) (harough a.minFac hp (Nat.minFac_dvd a))
    have hmain_nonneg : 0 ≤ C * ((x : ℝ) / Real.log y) := by
      have hyR : (1 : ℝ) < y := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hy)
      positivity
    have hr : (roughCount x y : ℝ) ≤ 1 := by exact_mod_cast hrough_le_one
    exact hr.trans (le_add_of_nonneg_left hmain_nonneg)

/-! ## Fixed powers -/

/-- A dyadic cutoff lying below `n^θ`. -/
def dyadicPowerExponent (θ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (θ * (Nat.log 2 n : ℝ))

/-- Natural dyadic cutoff corresponding to `dyadicPowerExponent`. -/
def dyadicPowerCutoff (θ : ℝ) (n : ℕ) : ℕ :=
  2 ^ dyadicPowerExponent θ n

/-- Sufficient logarithmic threshold ensuring a nontrivial dyadic exponent. -/
def fixedPowerLogThreshold (θ : ℝ) : ℕ :=
  Nat.ceil (2 / θ)

theorem dyadicPowerExponent_ge_two {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (hn : 2 ^ fixedPowerLogThreshold θ ≤ n) :
    2 ≤ dyadicPowerExponent θ n := by
  have hlog : fixedPowerLogThreshold θ ≤ Nat.log 2 n := by
    rw [← Nat.log_pow (by norm_num : 1 < 2) (fixedPowerLogThreshold θ)]
    exact Nat.log_mono_right hn
  have hceil : 2 / θ ≤ (fixedPowerLogThreshold θ : ℝ) := by
    exact Nat.le_ceil (2 / θ)
  have hmul : (2 : ℝ) ≤ θ * (Nat.log 2 n : ℝ) := by
    have heq : (2 : ℝ) = θ * (2 / θ) := by field_simp [hθ.ne']
    have hchain : 2 / θ ≤ (Nat.log 2 n : ℝ) :=
      hceil.trans (by exact_mod_cast hlog)
    rw [heq]
    exact mul_le_mul_of_nonneg_left hchain hθ.le
  exact Nat.le_floor hmul

theorem roughPowerResidual_dyadicPower_le {C θ : ℝ}
    (hC0 : 0 ≤ C)
    (hC : ∀ (b x L z : ℕ), 2 ≤ L → 2 ≤ z → z ≤ L →
      ((crudeSiftedInterval b x L z).card : ℝ) ≤
        C * ((L : ℝ) / Real.log z))
    (hθ : 0 < θ) {n : ℕ}
    (hn : 2 ^ fixedPowerLogThreshold θ ≤ n) :
    roughPowerResidualR n (dyadicPowerCutoff θ n) ≤
      4 * C / (θ * Real.log 2) := by
  let J := Nat.log 2 n
  let k := dyadicPowerExponent θ n
  have hk2 : 2 ≤ k := dyadicPowerExponent_ge_two hθ hn
  have hk1 : 1 ≤ k := by omega
  have hbase := roughPowerResidual_dyadic_le hC0 hC (n := n) (k := k) hk1
  change roughPowerResidualR n (2 ^ k) ≤ _
  have hθJ : (2 : ℝ) ≤ θ * (J : ℝ) := by
    have hlog : fixedPowerLogThreshold θ ≤ J := by
      dsimp [J]
      rw [← Nat.log_pow (by norm_num : 1 < 2) (fixedPowerLogThreshold θ)]
      exact Nat.log_mono_right hn
    have hceil : 2 / θ ≤ (fixedPowerLogThreshold θ : ℝ) := Nat.le_ceil _
    have heq : (2 : ℝ) = θ * (2 / θ) := by field_simp [hθ.ne']
    have hchain : 2 / θ ≤ (J : ℝ) := hceil.trans (by exact_mod_cast hlog)
    rw [heq]
    exact mul_le_mul_of_nonneg_left hchain hθ.le
  have hkLower : θ * (J : ℝ) / 2 ≤ (k : ℝ) := by
    have hfloor := Nat.lt_floor_add_one (θ * (J : ℝ))
    change θ * (J : ℝ) < (k : ℝ) + 1 at hfloor
    linarith
  have hJ1 : (1 : ℝ) ≤ J := by
    have hJpos : (0 : ℝ) < J := by
      by_contra h
      have hJnonneg : (0 : ℝ) ≤ J := Nat.cast_nonneg J
      have : (J : ℝ) = 0 := by linarith
      rw [this, mul_zero] at hθJ
      norm_num at hθJ
    exact_mod_cast (show 1 ≤ J by exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hJpos.ne'))
  have hratio : ((J + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 4 / θ := by
    rw [div_le_iff₀ (by exact_mod_cast hk1)]
    rw [show 4 / θ * (k : ℝ) = (4 * k) / θ by ring, le_div_iff₀ hθ]
    push_cast
    have hstep : θ * ((J : ℝ) + 1) ≤ θ * (2 * J) := by
      apply mul_le_mul_of_nonneg_left _ hθ.le
      linarith
    nlinarith [hkLower]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  calc
    roughPowerResidualR n (2 ^ k) ≤
        ((J + 1 : ℕ) : ℝ) * (C / ((k : ℝ) * Real.log 2)) := by
      simpa [J] using hbase
    _ = (C / Real.log 2) * (((J + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast (show k ≠ 0 by omega)]
    _ ≤ (C / Real.log 2) * (4 / θ) := by
      exact mul_le_mul_of_nonneg_left hratio (div_nonneg hC0 hlog2.le)
    _ = 4 * C / (θ * Real.log 2) := by field_simp [hθ.ne', hlog2.ne']

theorem dyadicPowerCutoff_cast_le_rpow {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (hn : 0 < n) :
    (dyadicPowerCutoff θ n : ℝ) ≤ (n : ℝ) ^ θ := by
  unfold dyadicPowerCutoff dyadicPowerExponent
  have hfloor :
      (Nat.floor (θ * (Nat.log 2 n : ℝ)) : ℝ) ≤
        θ * (Nat.log 2 n : ℝ) := Nat.floor_le (by positivity)
  rw [show (((2 ^ Nat.floor (θ * (Nat.log 2 n : ℝ)) : ℕ) : ℝ)) =
    (2 : ℝ) ^ (Nat.floor (θ * (Nat.log 2 n : ℝ)) : ℕ) by norm_num]
  rw [← Real.rpow_natCast]
  calc
    (2 : ℝ) ^ (Nat.floor (θ * (Nat.log 2 n : ℝ)) : ℝ) ≤
        (2 : ℝ) ^ (θ * (Nat.log 2 n : ℝ)) :=
      (Real.strictMono_rpow_of_base_gt_one (by norm_num)).monotone hfloor
    _ = ((2 : ℝ) ^ (Nat.log 2 n : ℕ)) ^ θ := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ (n : ℝ) ^ θ := by
      apply Real.rpow_le_rpow (by positivity) _ hθ.le
      exact_mod_cast Nat.pow_log_le_self 2 hn.ne'

/-- The paper's real fixed-power tail notation, with the natural-valued
subtraction and reciprocal exactly as elsewhere in the project. -/
noncomputable def realPowerTailWeightR (θ : ℝ) (n : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ a ∈ A with (n : ℝ) ^ θ ≤ (n - a : ℕ),
    1 / ((n - a : ℕ) : ℝ)

/-- Reciprocal sum over primes in the real interval `n^θ ≤ p < n`. -/
noncomputable def realPowerTailPrimeSumR (θ : ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ n.primesBelow with
    (n : ℝ) ^ θ ≤ ((p : ℕ) : ℝ), 1 / ((p : ℕ) : ℝ)

theorem realPowerTailWeightR_le_dyadic {θ : ℝ} (hθ : 0 < θ)
    {n : ℕ} {A : Finset ℕ} (hn : 0 < n) :
    realPowerTailWeightR θ n A ≤ powerTailWeightR n (dyadicPowerCutoff θ n) A := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨ha.1, ?_⟩
    exact_mod_cast (dyadicPowerCutoff_cast_le_rpow hθ hn).trans ha.2
  · intro a ha hnot
    positivity

theorem dyadicPrimeSum_le_realPowerPrimeSum_add_band {θ : ℝ}
    (n : ℕ) :
    powerTailPrimeSumR n (dyadicPowerCutoff θ n) ≤
      realPowerTailPrimeSumR θ n +
        ∑ p ∈ n.primesBelow with
          dyadicPowerCutoff θ n ≤ p ∧
            (p : ℝ) < (n : ℝ) ^ θ, 1 / (p : ℝ) := by
  classical
  unfold powerTailPrimeSumR realPowerTailPrimeSumR
  rw [← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_union]
      by_cases hreal : (n : ℝ) ^ θ ≤ p
      · exact Or.inl (Finset.mem_filter.mpr ⟨hp.1, hreal⟩)
      · exact Or.inr (Finset.mem_filter.mpr
          ⟨hp.1, by exact_mod_cast hp.2, lt_of_not_ge hreal⟩)
    · intro p hp hnot
      positivity
  · rw [Finset.disjoint_left]
    intro p hreal hband
    exact (not_lt_of_ge (Finset.mem_filter.mp hreal).2)
      (Finset.mem_filter.mp hband).2.2

theorem primeBandSum_le_logRatio {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (hn : 0 < n) :
    (∑ p ∈ n.primesBelow with
        dyadicPowerCutoff θ n ≤ p ∧
          (p : ℝ) < (n : ℝ) ^ θ, 1 / (p : ℝ)) ≤
      ((Nat.ceil ((n : ℝ) ^ θ) : ℕ) - dyadicPowerCutoff θ n : ℝ) /
        dyadicPowerCutoff θ n := by
  classical
  let S := n.primesBelow.filter fun p ↦
    dyadicPowerCutoff θ n ≤ p ∧ (p : ℝ) < (n : ℝ) ^ θ
  have hcutpos : 0 < dyadicPowerCutoff θ n := Nat.pow_pos (by omega : 0 < 2)
  have hterm : ∀ p ∈ S,
      1 / (p : ℝ) ≤ 1 / (dyadicPowerCutoff θ n : ℝ) := by
    intro p hp
    exact one_div_le_one_div_of_le (by exact_mod_cast hcutpos) (by
      exact_mod_cast (Finset.mem_filter.mp hp).2.1)
  have hsubset : S ⊆ Finset.Ico (dyadicPowerCutoff θ n)
      (Nat.ceil ((n : ℝ) ^ θ)) := by
    intro p hp
    have hdata := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_Ico]
    refine ⟨hdata.1, ?_⟩
    rw [← Nat.cast_lt (α := ℝ)]
    exact hdata.2.trans_le (Nat.le_ceil _)
  have hcutceil : dyadicPowerCutoff θ n ≤ Nat.ceil ((n : ℝ) ^ θ) := by
    exact_mod_cast (dyadicPowerCutoff_cast_le_rpow hθ hn).trans (Nat.le_ceil _)
  calc
    (∑ p ∈ S, 1 / (p : ℝ)) ≤
        ∑ _p ∈ S, 1 / (dyadicPowerCutoff θ n : ℝ) :=
      Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (1 / (dyadicPowerCutoff θ n : ℝ)) := by simp
    _ ≤ ((Finset.Ico (dyadicPowerCutoff θ n)
          (Nat.ceil ((n : ℝ) ^ θ))).card : ℝ) *
          (1 / (dyadicPowerCutoff θ n : ℝ)) := by
      gcongr
    _ = ((Nat.ceil ((n : ℝ) ^ θ) : ℕ) - dyadicPowerCutoff θ n : ℝ) /
        dyadicPowerCutoff θ n := by
      simp [Nat.cast_sub hcutceil]
      ring

theorem primeBandSum_le_three {θ : ℝ} (hθ : 0 < θ) (hθone : θ < 1) {n : ℕ}
    (hn : 2 ^ fixedPowerLogThreshold θ ≤ n) :
    (∑ p ∈ n.primesBelow with
        dyadicPowerCutoff θ n ≤ p ∧
          (p : ℝ) < (n : ℝ) ^ θ, 1 / (p : ℝ)) ≤ 3 := by
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < 2)) hn
  have hk2 := dyadicPowerExponent_ge_two hθ hn
  have hcut : (4 : ℕ) ≤ dyadicPowerCutoff θ n := by
    exact Nat.pow_le_pow_right (by omega : 0 < 2) hk2
  have hfloor := Nat.lt_floor_add_one (θ * (Nat.log 2 n : ℝ))
  have hpowUpper : (n : ℝ) ^ θ < 4 * dyadicPowerCutoff θ n := by
    let J := Nat.log 2 n
    let k := dyadicPowerExponent θ n
    have hnUpperNat : n < 2 ^ (J + 1) := by
      simpa [J, Nat.succ_eq_add_one] using
        Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have hnUpperR : (n : ℝ) < (2 : ℝ) ^ (J + 1 : ℕ) := by exact_mod_cast hnUpperNat
    have hfloor := Nat.lt_floor_add_one (θ * (J : ℝ))
    change θ * (J : ℝ) < (k : ℝ) + 1 at hfloor
    have hexp : θ * ((J : ℝ) + 1) < (k : ℝ) + 2 := by
      ring_nf at ⊢
      linarith
    calc
      (n : ℝ) ^ θ < ((2 : ℝ) ^ (J + 1 : ℕ)) ^ θ :=
        Real.rpow_lt_rpow (by positivity) hnUpperR hθ
      _ = (2 : ℝ) ^ (θ * ((J : ℝ) + 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        push_cast
        ring
      _ < (2 : ℝ) ^ ((k : ℝ) + 2) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
      _ = 4 * dyadicPowerCutoff θ n := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
        simp [dyadicPowerCutoff, k]
        ring
  have hceilUpper : Nat.ceil ((n : ℝ) ^ θ) ≤ 4 * dyadicPowerCutoff θ n :=
    Nat.ceil_le.mpr (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hpowUpper.le)
  have hband := primeBandSum_le_logRatio hθ hnpos
  calc
    _ ≤ ((Nat.ceil ((n : ℝ) ^ θ) : ℕ) - dyadicPowerCutoff θ n : ℝ) /
        dyadicPowerCutoff θ n := hband
    _ ≤ 3 := by
      rw [div_le_iff₀ (by exact_mod_cast (Nat.pow_pos (by omega : 0 < 2) :
        0 < dyadicPowerCutoff θ n))]
      norm_num
      have hc : (Nat.ceil ((n : ℝ) ^ θ) : ℝ) ≤
          (4 : ℝ) * dyadicPowerCutoff θ n := by exact_mod_cast hceilUpper
      nlinarith

/-- Explicit finite fixed-power estimate obtained from one absolute crude
sieve constant. -/
theorem powerTail_fixedPower_of_crudeConstant {C θ : ℝ}
    (hC0 : 0 ≤ C)
    (hC : ∀ (b x L z : ℕ), 2 ≤ L → 2 ≤ z → z ≤ L →
      ((crudeSiftedInterval b x L z).card : ℝ) ≤
        C * ((L : ℝ) / Real.log z))
    (hθ : 0 < θ) (hθone : θ < 1) {n : ℕ}
    (hn : 2 ^ fixedPowerLogThreshold θ ≤ n) {A : Finset ℕ}
    (hA : Admissible n A) :
    realPowerTailWeightR θ n A ≤
      realPowerTailPrimeSumR θ n + 4 + 4 * C / (θ * Real.log 2) := by
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < 2)) hn
  have hcutpos : 0 < dyadicPowerCutoff θ n := Nat.pow_pos (by omega : 0 < 2)
  have htail := realPowerTailWeightR_le_dyadic hθ (A := A) hnpos
  have hassign := powerTailWeightR_le_primeSum_add_small_add_residual
    (n := n) (Y := dyadicPowerCutoff θ n) (A := A) hA hcutpos
  have hsmall := primesBelow_card_div_self_le_one hcutpos
  have hresid := roughPowerResidual_dyadicPower_le hC0 hC hθ hn
  have hprime := dyadicPrimeSum_le_realPowerPrimeSum_add_band (θ := θ) n
  have hband := primeBandSum_le_three hθ hθone hn
  linarith

/-- **Fixed power tails are harmless** (`cor:power-tail`).

This is the exact quantified meaning of the paper's `O_θ(1)`: for each
fixed `0 < θ < 1`, a constant and starting point are exhibited
existentially, after which the estimate holds for every admissible finite set.
The proof is unconditional and the constant is explicitly assembled from the
absolute constant in `exists_crudeIntervalSieve_absoluteConstant`. -/
theorem exists_powerTail_fixedPower_constant (θ : ℝ)
    (hθ : 0 < θ) (hθone : θ < 1) :
    ∃ Cθ : ℝ, 0 < Cθ ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ A : Finset ℕ, Admissible n A →
        realPowerTailWeightR θ n A ≤ realPowerTailPrimeSumR θ n + Cθ := by
  obtain ⟨C, hCpos, hC⟩ := exists_crudeIntervalSieve_absoluteConstant
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨4 + 4 * C / (θ * Real.log 2), by positivity,
    2 ^ fixedPowerLogThreshold θ, ?_⟩
  intro n hn A hA
  simpa [add_assoc] using powerTail_fixedPower_of_crudeConstant hCpos.le hC
    hθ hθone hn hA
end

end ErdosAverageCertificates
