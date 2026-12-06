module
public import ErdosAverageCertificates.Certificates.PartialSummation
public import ErdosAverageCertificates.Analytic.SieveDimension
public import ErdosAverageCertificates.Analytic.PoissonTail
public import ErdosAverageCertificates.Analytic.ElementarySymmetric
public import ErdosAverageCertificates.Analytic.LogPrimeTail
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic

@[expose] public section


/-!
# Exact finite infrastructure for a long-interval two-class sieve

This module starts from the literal finite objects occurring in the paper's
long-interval sieve lemma.  A local system `Ω` assigns a finite set of canonical
residues to every prime.  The definitions below form the product modulus, its
CRT residue set, and the corresponding subset of an arbitrary integer interval.

The first part is purely finite: it proves the exact CRT cardinality and the
exact complete-period count.  Later results record explicit discrepancy bounds
for incomplete periods.  No asymptotic sieve statement is used in these proofs.
-/

open scoped BigOperators
open Filter Topology

namespace ErdosAverageCertificates

noncomputable section

/-- The product of the moduli in a finite set.  In the sieve application the
set consists of distinct primes, so this is the squarefree sieve modulus. -/
def longSieveModulus (P : Finset ℕ) : ℕ :=
  ∏ p ∈ P, p

/-- `Ω p` consists of canonical natural representatives modulo `p`. -/
def IsCanonicalResidueSystem (P : Finset ℕ) (Ω : ℕ → Finset ℕ) : Prop :=
  ∀ p ∈ P, Ω p ⊆ Finset.range p

/-- The local hypotheses from the two-class sieve: every modulus is prime,
every residue is canonical, fewer than all residue classes are forbidden, and
at most two classes are forbidden. -/
def IsAdmissibleTwoClassSystem (P : Finset ℕ) (Ω : ℕ → Finset ℕ) : Prop :=
  (∀ p ∈ P, p.Prime) ∧
    IsCanonicalResidueSystem P Ω ∧
    (∀ p ∈ P, (Ω p).card < p) ∧
    (∀ p ∈ P, (Ω p).card ≤ 2)

/-- Canonical residues modulo the product satisfying every local condition. -/
def longCRTResidues (P : Finset ℕ) (Ω : ℕ → Finset ℕ) : Finset ℕ :=
  (Finset.range (longSieveModulus P)).filter fun r ↦
    ∀ p ∈ P, r % p ∈ Ω p

@[simp]
theorem mem_longCRTResidues {P : Finset ℕ} {Ω : ℕ → Finset ℕ} {r : ℕ} :
    r ∈ longCRTResidues P Ω ↔
      r < longSieveModulus P ∧ ∀ p ∈ P, r % p ∈ Ω p := by
  simp [longCRTResidues]

/-- The product of the local cardinalities, denoted `ν(q)` in the paper. -/
def longSieveNu (P : Finset ℕ) (Ω : ℕ → Finset ℕ) : ℕ :=
  ∏ p ∈ P, (Ω p).card

/-- Assignments of one allowed canonical residue at every modulus. -/
def longCRTAssignments (P : Finset ℕ) (Ω : ℕ → Finset ℕ) :
    Finset (P → ℕ) :=
  Fintype.piFinset fun p : P ↦ Ω p

@[simp]
theorem mem_longCRTAssignments {P : Finset ℕ} {Ω : ℕ → Finset ℕ} {a : P → ℕ} :
    a ∈ longCRTAssignments P Ω ↔ ∀ p : P, a p ∈ Ω p := by
  simp [longCRTAssignments, Fintype.mem_piFinset]

theorem longSieveModulus_pos {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) : 0 < longSieveModulus P := by
  simp only [longSieveModulus]
  apply Finset.prod_pos
  intro p hp
  exact (hprime p hp).pos

private theorem longSieve_pairwise_coprime {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) :
    Set.Pairwise (↑(Finset.univ : Finset P))
      (Function.onFun Nat.Coprime fun p : P ↦ (p : ℕ)) := by
  intro p _ q _ hpq
  exact (Nat.coprime_primes (hprime p p.property) (hprime q q.property)).2
    (Subtype.coe_ne_coe.mpr hpq)

/-- The canonical CRT solution attached to a tuple of local residues. -/
def longCRTSolution (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (a : P → ℕ) : ℕ :=
  Nat.chineseRemainderOfFinset a (fun p : P ↦ (p : ℕ)) Finset.univ
    (fun p _ ↦ (hprime p p.property).ne_zero)
    (longSieve_pairwise_coprime hprime)

theorem longCRTSolution_lt_modulus {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (a : P → ℕ) :
    longCRTSolution P hprime a < longSieveModulus P := by
  rw [longSieveModulus, ← Finset.prod_attach P (fun p ↦ p)]
  simpa [longCRTSolution] using
    Nat.chineseRemainderOfFinset_lt_prod a (fun p : P ↦ (p : ℕ))
      (t := Finset.univ) (fun p _ ↦ (hprime p p.property).ne_zero)
      (longSieve_pairwise_coprime hprime)

theorem longCRTSolution_modEq {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (a : P → ℕ) (p : P) :
    longCRTSolution P hprime a ≡ a p [MOD (p : ℕ)] := by
  exact (Nat.chineseRemainderOfFinset a (fun p : P ↦ (p : ℕ)) Finset.univ
    (fun p _ ↦ (hprime p p.property).ne_zero)
    (longSieve_pairwise_coprime hprime)).property p (by simp)

theorem longCRTSolution_mod {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (a : P → ℕ) (p : P)
    (ha : a p < p) :
    longCRTSolution P hprime a % p = a p := by
  have h := longCRTSolution_modEq hprime a p
  change longCRTSolution P hprime a % p = a p % p at h
  simpa [Nat.mod_eq_of_lt ha] using h

private theorem modEq_longSieveModulus {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) {a b : ℕ}
    (hlocal : ∀ p ∈ P, a ≡ b [MOD p]) :
    a ≡ b [MOD longSieveModulus P] := by
  classical
  induction P using Finset.induction_on with
  | empty => exact Nat.modEq_one
  | @insert p P hp ih =>
      have hpp : p.Prime := hprime p (by simp)
      have hrest : ∀ q ∈ P, q.Prime := by
        intro q hq
        exact hprime q (by simp [hq])
      have hcop : p.Coprime (∏ q ∈ P, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        exact (Nat.coprime_primes hpp (hrest q hq)).2 (by
          intro hpq
          subst q
          exact hp hq)
      rw [longSieveModulus, Finset.prod_insert hp]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨hlocal p (by simp), ih hrest (fun q hq ↦ hlocal q (by simp [hq]))⟩

/-- The CRT gives exactly the product of the local cardinalities. -/
theorem card_longCRTResidues {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hcanonical : IsCanonicalResidueSystem P Ω) :
    (longCRTResidues P Ω).card = longSieveNu P Ω := by
  classical
  have hassign : (longCRTAssignments P Ω).card = longSieveNu P Ω := by
    simp only [longCRTAssignments, Fintype.card_piFinset, longSieveNu,
      Finset.univ_eq_attach]
    exact Finset.prod_attach P (fun p ↦ (Ω p).card)
  rw [← hassign]
  change (longCRTResidues P Ω).card = (longCRTAssignments P Ω).card
  symm
  apply Finset.card_bij (fun a _ ↦ longCRTSolution P hprime a)
  · intro a ha
    rw [mem_longCRTResidues]
    refine ⟨longCRTSolution_lt_modulus hprime a, ?_⟩
    intro p hp
    let pp : P := ⟨p, hp⟩
    have hap : a pp ∈ Ω p := mem_longCRTAssignments.mp ha pp
    have halt : a pp < p := Finset.mem_range.mp (hcanonical p hp hap)
    rw [longCRTSolution_mod hprime a pp halt]
    exact hap
  · intro a₁ ha₁ a₂ ha₂ heq
    funext p
    have ha₁p : a₁ p < p := Finset.mem_range.mp
      (hcanonical p p.property (mem_longCRTAssignments.mp ha₁ p))
    have ha₂p : a₂ p < p := Finset.mem_range.mp
      (hcanonical p p.property (mem_longCRTAssignments.mp ha₂ p))
    have hmod : a₁ p ≡ a₂ p [MOD (p : ℕ)] :=
      (longCRTSolution_modEq hprime a₁ p).symm.trans
        (heq ▸ longCRTSolution_modEq hprime a₂ p)
    exact hmod.eq_of_lt_of_lt ha₁p ha₂p
  · intro r hr
    let a : P → ℕ := fun p ↦ r % p
    have ha : a ∈ longCRTAssignments P Ω := by
      rw [mem_longCRTAssignments]
      intro p
      exact (mem_longCRTResidues.mp hr).2 p p.property
    refine ⟨a, ha, ?_⟩
    have hmod : r ≡ longCRTSolution P hprime a [MOD longSieveModulus P] := by
      apply modEq_longSieveModulus hprime
      intro p hp
      have hrmod : r ≡ r % p [MOD p] := by simp [Nat.ModEq]
      exact hrmod.trans (longCRTSolution_modEq hprime a ⟨p, hp⟩).symm
    exact (hmod.eq_of_lt_of_lt (mem_longCRTResidues.mp hr).1
      (longCRTSolution_lt_modulus hprime a)).symm

/-- Under the two-class hypothesis, the CRT remainder bound in the paper is
at most `2^|P|`. -/
theorem card_longCRTResidues_le_two_pow {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (h : IsAdmissibleTwoClassSystem P Ω) :
    (longCRTResidues P Ω).card ≤ 2 ^ P.card := by
  rw [card_longCRTResidues h.1 h.2.1, longSieveNu]
  calc
    ∏ p ∈ P, (Ω p).card ≤ ∏ _p ∈ P, 2 := by
      gcongr with p hp
      exact h.2.2.2 p hp
    _ = 2 ^ P.card := by simp

/-! ## Exact counts in an arbitrary integer interval -/

/-- The paper's integer interval of length exactly `N`, with half-open
endpoints `[a,a+N)`. -/
def longIntegerInterval (a : ℤ) (N : ℕ) : Finset ℤ :=
  Finset.Ico a (a + N)

@[simp]
theorem mem_longIntegerInterval {a : ℤ} {N : ℕ} {m : ℤ} :
    m ∈ longIntegerInterval a N ↔ a ≤ m ∧ m < a + N := by
  simp [longIntegerInterval]

theorem card_longIntegerInterval (a : ℤ) (N : ℕ) :
    (longIntegerInterval a N).card = N := by
  simp [longIntegerInterval]

/-- One residue class modulo `q`, restricted to the integer interval. -/
def longResidueClass (a : ℤ) (N q r : ℕ) : Finset ℤ :=
  (longIntegerInterval a N).filter fun m ↦
    m ≡ (r : ℤ) [ZMOD (q : ℤ)]

@[simp]
theorem mem_longResidueClass {a : ℤ} {N q r : ℕ} {m : ℤ} :
    m ∈ longResidueClass a N q r ↔
      a ≤ m ∧ m < a + N ∧ m ≡ (r : ℤ) [ZMOD (q : ℤ)] := by
  simp [longResidueClass, and_assoc]

/-- Exact ceiling formula for the number of hits of one residue class. -/
theorem card_longResidueClass_eq_ceils {a : ℤ} {N q r : ℕ} (hq : 0 < q) :
    ((longResidueClass a N q r).card : ℤ) =
      ⌈(((a + N : ℤ) : ℚ) - r) / q⌉ - ⌈((a : ℚ) - r) / q⌉ := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hmonoQ : (((a : ℚ) - r) / q) ≤ ((((a + N : ℤ) : ℚ) - r) / q) := by
    have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
    apply div_le_div_of_nonneg_right _ hqQ.le
    norm_num
  have hmono := Int.ceil_mono hmonoQ
  rw [longResidueClass, longIntegerInterval,
    Int.Ico_filter_modEq_card a (a + N) hqz (r : ℤ)]
  norm_num only [Int.cast_natCast]
  rw [max_eq_left (sub_nonneg.mpr hmono)]

/-- A single congruence class differs from its density `1/q` by at most one,
uniformly in both endpoints. -/
theorem abs_card_longResidueClass_sub_main_le_one {a : ℤ} {N q r : ℕ}
    (hq : 0 < q) :
    |(((longResidueClass a N q r).card : ℤ) : ℚ) - (N : ℚ) / q| ≤ 1 := by
  let x₀ : ℚ := ((a : ℚ) - r) / q
  let x₁ : ℚ := (((a + N : ℤ) : ℚ) - r) / q
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hx : x₁ - x₀ = (N : ℚ) / q := by
    dsimp [x₀, x₁]
    field_simp
    push_cast
    ring
  have hx₀lo : x₀ ≤ (⌈x₀⌉ : ℚ) := Int.le_ceil x₀
  have hx₀hi : (⌈x₀⌉ : ℚ) < x₀ + 1 := Int.ceil_lt_add_one x₀
  have hx₁lo : x₁ ≤ (⌈x₁⌉ : ℚ) := Int.le_ceil x₁
  have hx₁hi : (⌈x₁⌉ : ℚ) < x₁ + 1 := Int.ceil_lt_add_one x₁
  rw [card_longResidueClass_eq_ceils hq]
  change |((⌈x₁⌉ - ⌈x₀⌉ : ℤ) : ℚ) - (N : ℚ) / q| ≤ 1
  rw [Int.cast_sub]
  apply abs_le.mpr
  constructor <;> linarith

/-- The interval points lying in one of the simultaneous CRT residue classes. -/
def longCRTIntervalSet (a : ℤ) (N : ℕ) (P : Finset ℕ)
    (Ω : ℕ → Finset ℕ) : Finset ℤ :=
  (longCRTResidues P Ω).biUnion fun r ↦
    longResidueClass a N (longSieveModulus P) r

@[simp]
theorem mem_longCRTIntervalSet {a : ℤ} {N : ℕ} {P : Finset ℕ}
    {Ω : ℕ → Finset ℕ} {m : ℤ} :
    m ∈ longCRTIntervalSet a N P Ω ↔
      ∃ r ∈ longCRTResidues P Ω,
        m ∈ longResidueClass a N (longSieveModulus P) r := by
  simp [longCRTIntervalSet]

private theorem longResidueClasses_pairwiseDisjoint {a : ℤ} {N q : ℕ}
    {R : Finset ℕ} (hR : R ⊆ Finset.range q) :
    (R : Set ℕ).PairwiseDisjoint fun r ↦ longResidueClass a N q r := by
  intro r hr s hs hrs
  change Disjoint (longResidueClass a N q r) (longResidueClass a N q s)
  rw [Finset.disjoint_left]
  intro m hmr hms
  have hmr' := (mem_longResidueClass.mp hmr).2.2
  have hms' := (mem_longResidueClass.mp hms).2.2
  have hrsmodZ : (r : ℤ) ≡ (s : ℤ) [ZMOD (q : ℤ)] := hmr'.symm.trans hms'
  have hrsmod : r ≡ s [MOD q] := Int.natCast_modEq_iff.mp hrsmodZ
  have hrq : r < q := Finset.mem_range.mp (hR hr)
  have hsq : s < q := Finset.mem_range.mp (hR hs)
  exact hrs (hrsmod.eq_of_lt_of_lt hrq hsq)

/-- Exact decomposition of the CRT interval count into its disjoint residue
classes. -/
theorem card_longCRTIntervalSet {a : ℤ} {N : ℕ} {P : Finset ℕ}
    {Ω : ℕ → Finset ℕ} :
    (longCRTIntervalSet a N P Ω).card =
      ∑ r ∈ longCRTResidues P Ω,
        (longResidueClass a N (longSieveModulus P) r).card := by
  rw [longCRTIntervalSet, Finset.card_biUnion]
  apply longResidueClasses_pairwiseDisjoint
  intro r hr
  exact Finset.mem_range.mpr (mem_longCRTResidues.mp hr).1

/-- Uniform incomplete-period remainder for an arbitrary CRT residue family.
This is the exact finite statement `|r_q| ≤ ν(q)` used by the paper. -/
theorem abs_card_longCRTIntervalSet_sub_main_le {a : ℤ} {N : ℕ}
    {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) :
    |((longCRTIntervalSet a N P Ω).card : ℚ) -
      ((longCRTResidues P Ω).card : ℚ) * (N : ℚ) / longSieveModulus P| ≤
        (longCRTResidues P Ω).card := by
  let R := longCRTResidues P Ω
  let q := longSieveModulus P
  have hq : 0 < q := longSieveModulus_pos hprime
  have hcard := card_longCRTIntervalSet (a := a) (N := N) (P := P) (Ω := Ω)
  change
    |((longCRTIntervalSet a N P Ω).card : ℚ) -
      (R.card : ℚ) * (N : ℚ) / q| ≤ R.card
  rw [hcard]
  push_cast
  have hrearrange :
      (∑ r ∈ R, ((longResidueClass a N q r).card : ℚ)) -
          (R.card : ℚ) * (N : ℚ) / q =
        ∑ r ∈ R,
          (((longResidueClass a N q r).card : ℚ) - (N : ℚ) / q) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hrearrange]
  calc
    |∑ r ∈ R,
        (((longResidueClass a N q r).card : ℚ) - (N : ℚ) / q)| ≤
        ∑ r ∈ R,
          |((longResidueClass a N q r).card : ℚ) - (N : ℚ) / q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (1 : ℚ) := by
      gcongr with r hr
      have h := abs_card_longResidueClass_sub_main_le_one
        (a := a) (N := N) (q := q) (r := r) hq
      norm_cast at h ⊢
    _ = R.card := by simp

/-- The same CRT remainder with the product `ν(q)` substituted explicitly. -/
theorem abs_card_longCRTIntervalSet_sub_nu_main_le {a : ℤ} {N : ℕ}
    {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hcanonical : IsCanonicalResidueSystem P Ω) :
    |((longCRTIntervalSet a N P Ω).card : ℚ) -
      (longSieveNu P Ω : ℚ) * (N : ℚ) / longSieveModulus P| ≤
        longSieveNu P Ω := by
  simpa [card_longCRTResidues hprime hcanonical] using
    abs_card_longCRTIntervalSet_sub_main_le
      (a := a) (N := N) (P := P) (Ω := Ω) hprime

/-- The canonical locally allowed residues, obtained by deleting the forbidden
classes from a complete residue system. -/
def longAllowedResidues (Ω : ℕ → Finset ℕ) (p : ℕ) : Finset ℕ :=
  Finset.range p \ Ω p

@[simp]
theorem mem_longAllowedResidues {p r : ℕ} {Ω : ℕ → Finset ℕ} :
    r ∈ longAllowedResidues Ω p ↔ r < p ∧ r ∉ Ω p := by
  simp [longAllowedResidues]

theorem longAllowedResidues_canonical (P : Finset ℕ) (Ω : ℕ → Finset ℕ) :
    IsCanonicalResidueSystem P (longAllowedResidues Ω) := by
  intro p hp r hr
  exact Finset.mem_sdiff.mp hr |>.1

theorem card_longAllowedResidues {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hcanonical : IsCanonicalResidueSystem P Ω) {p : ℕ} (hp : p ∈ P) :
    (longAllowedResidues Ω p).card = p - (Ω p).card := by
  simpa [longAllowedResidues] using
    Finset.card_sdiff_of_subset (hcanonical p hp)

/-- Number of globally allowed residue classes modulo the sieve modulus. -/
def longAllowedNu (P : Finset ℕ) (Ω : ℕ → Finset ℕ) : ℕ :=
  ∏ p ∈ P, (p - (Ω p).card)

theorem longSieveNu_allowed {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hcanonical : IsCanonicalResidueSystem P Ω) :
    longSieveNu P (longAllowedResidues Ω) = longAllowedNu P Ω := by
  simp only [longSieveNu, longAllowedNu]
  apply Finset.prod_congr rfl
  intro p hp
  exact card_longAllowedResidues hcanonical hp

theorem card_longAllowedCRTResidues {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hcanonical : IsCanonicalResidueSystem P Ω) :
    (longCRTResidues P (longAllowedResidues Ω)).card = longAllowedNu P Ω := by
  rw [card_longCRTResidues hprime (longAllowedResidues_canonical P Ω)]
  exact longSieveNu_allowed hcanonical

/-- The finite sifted set: points in `[a,a+N)` avoiding every forbidden local
class.  Its CRT-union definition makes periodicity and counting literal. -/
def longSiftedInterval (a : ℤ) (N : ℕ) (P : Finset ℕ)
    (Ω : ℕ → Finset ℕ) : Finset ℤ :=
  longCRTIntervalSet a N P (longAllowedResidues Ω)

/-- The exact finite Euler product occurring as the main density. -/
def longSieveDensityQ (P : Finset ℕ) (Ω : ℕ → Finset ℕ) : ℚ :=
  ∏ p ∈ P, (1 - ((Ω p).card : ℚ) / p)

/-- The quotient "number of allowed classes / period" is exactly the local
Euler product. -/
theorem longAllowedNu_div_modulus_eq_density {P : Finset ℕ}
    {Ω : ℕ → Finset ℕ} (hprime : ∀ p ∈ P, p.Prime)
    (hcanonical : IsCanonicalResidueSystem P Ω) :
    (longAllowedNu P Ω : ℚ) / longSieveModulus P = longSieveDensityQ P Ω := by
  simp only [longAllowedNu, longSieveModulus, Nat.cast_prod, longSieveDensityQ]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hcard : (Ω p).card ≤ p := by
    simpa using Finset.card_le_card (hcanonical p hp)
  rw [Nat.cast_sub hcard]
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast (hprime p hp).ne_zero
  field_simp

/-- Every residue class occurs exactly once in an interval of one full period. -/
theorem card_longResidueClass_period {a : ℤ} {q r : ℕ} (hq : 0 < q) :
    (longResidueClass a q q r).card = 1 := by
  have hcount := card_longResidueClass_eq_ceils (a := a) (N := q) (q := q) (r := r) hq
  have hshift :
      ((((a + q : ℤ) : ℚ) - r) / q) = ((a : ℚ) - r) / q + 1 := by
    have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
    field_simp
    push_cast
    ring
  rw [hshift, Int.ceil_add_one] at hcount
  omega

/-- Exact complete-period count for an arbitrary CRT residue family. -/
theorem card_longCRTIntervalSet_period {a : ℤ} {P : Finset ℕ}
    {Ω : ℕ → Finset ℕ} (hprime : ∀ p ∈ P, p.Prime) :
    (longCRTIntervalSet a (longSieveModulus P) P Ω).card =
      (longCRTResidues P Ω).card := by
  rw [card_longCRTIntervalSet]
  simp_rw [card_longResidueClass_period (longSieveModulus_pos hprime)]
  simp

/-- Exact complete-period count for the sifted set. -/
theorem card_longSiftedInterval_period {a : ℤ} {P : Finset ℕ}
    {Ω : ℕ → Finset ℕ} (hprime : ∀ p ∈ P, p.Prime)
    (hcanonical : IsCanonicalResidueSystem P Ω) :
    (longSiftedInterval a (longSieveModulus P) P Ω).card =
      longAllowedNu P Ω := by
  rw [longSiftedInterval, card_longCRTIntervalSet_period hprime,
    card_longAllowedCRTResidues hprime hcanonical]

/-- Fully explicit finite sifted-count estimate.  It has the exact Euler-product
main term and the complete-period boundary error. -/
theorem abs_card_longSiftedInterval_sub_density_main_le {a : ℤ} {N : ℕ}
    {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hcanonical : IsCanonicalResidueSystem P Ω) :
    |((longSiftedInterval a N P Ω).card : ℚ) -
      (N : ℚ) * longSieveDensityQ P Ω| ≤ longAllowedNu P Ω := by
  have h := abs_card_longCRTIntervalSet_sub_nu_main_le
    (a := a) (N := N) (P := P) (Ω := longAllowedResidues Ω) hprime
      (longAllowedResidues_canonical P Ω)
  rw [longSieveNu_allowed hcanonical] at h
  have hmain :
      (N : ℚ) * longSieveDensityQ P Ω =
        (longAllowedNu P Ω : ℚ) * (N : ℚ) / longSieveModulus P := by
    rw [← longAllowedNu_div_modulus_eq_density hprime hcanonical]
    ring
  simpa only [longSiftedInterval, hmain] using h

/-! ## Direct forbidden-residue semantics -/

/-- An integer avoids every explicitly forbidden local residue. -/
def AvoidsLongForbidden (P : Finset ℕ) (Ω : ℕ → Finset ℕ) (m : ℤ) : Prop :=
  ∀ p ∈ P, ∀ r ∈ Ω p, ¬m ≡ (r : ℤ) [ZMOD (p : ℤ)]

/-- Literal interval/filter presentation of the sifted set. -/
def directLongSiftedInterval (a : ℤ) (N : ℕ) (P : Finset ℕ)
    (Ω : ℕ → Finset ℕ) : Finset ℤ := by
  classical
  exact (longIntegerInterval a N).filter (AvoidsLongForbidden P Ω)

@[simp]
theorem mem_directLongSiftedInterval {a : ℤ} {N : ℕ} {P : Finset ℕ}
    {Ω : ℕ → Finset ℕ} {m : ℤ} :
    m ∈ directLongSiftedInterval a N P Ω ↔
      a ≤ m ∧ m < a + N ∧ AvoidsLongForbidden P Ω m := by
  simp [directLongSiftedInterval, and_assoc]

private theorem prime_dvd_longSieveModulus {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) :
    p ∣ longSieveModulus P := by
  exact Finset.dvd_prod_of_mem (fun x ↦ x) hp

/-- The CRT-union definition of the sifted set is exactly the literal
forbidden-residue filter, for arbitrary integer starts. -/
theorem longSiftedInterval_eq_direct {a : ℤ} {N : ℕ} {P : Finset ℕ}
    {Ω : ℕ → Finset ℕ} (hprime : ∀ p ∈ P, p.Prime)
    (hcanonical : IsCanonicalResidueSystem P Ω) :
    longSiftedInterval a N P Ω = directLongSiftedInterval a N P Ω := by
  classical
  ext m
  constructor
  · intro hm
    obtain ⟨r, hrR, hmr⟩ := mem_longCRTIntervalSet.mp hm
    have hmI := mem_longResidueClass.mp hmr
    have hmCong := hmI.2.2
    rw [mem_directLongSiftedInterval]
    refine ⟨hmI.1, hmI.2.1, ?_⟩
    intro p hp s hs hms
    have hpdivNat : p ∣ longSieveModulus P := prime_dvd_longSieveModulus hp
    have hpdivInt : (p : ℤ) ∣ (longSieveModulus P : ℤ) := by
      exact_mod_cast hpdivNat
    have hrsZ : (r : ℤ) ≡ (s : ℤ) [ZMOD (p : ℤ)] :=
      (hmCong.of_dvd hpdivInt).symm.trans hms
    have hrs : r ≡ s [MOD p] := Int.natCast_modEq_iff.mp hrsZ
    have hslt : s < p := Finset.mem_range.mp (hcanonical p hp hs)
    have hrmod : r % p = s := by
      change r % p = s % p at hrs
      simpa [Nat.mod_eq_of_lt hslt] using hrs
    have hrAllowed := (mem_longCRTResidues.mp hrR).2 p hp
    have hrNot : r % p ∉ Ω p := (mem_longAllowedResidues.mp hrAllowed).2
    exact hrNot (hrmod ▸ hs)
  · intro hm
    rw [mem_directLongSiftedInterval] at hm
    let q := longSieveModulus P
    have hq : 0 < q := longSieveModulus_pos hprime
    let z : ℤ := m % (q : ℤ)
    let r : ℕ := z.toNat
    have hqInt : (0 : ℤ) < q := by exact_mod_cast hq
    have hz0 : 0 ≤ z := Int.emod_nonneg m (ne_of_gt hqInt)
    have hzlt : z < (q : ℤ) := Int.emod_lt_of_pos m hqInt
    have hcast : (r : ℤ) = z := Int.toNat_of_nonneg hz0
    have hrlt : r < q := by
      rw [← Int.ofNat_lt, hcast]
      exact hzlt
    have hmCong : m ≡ (r : ℤ) [ZMOD (q : ℤ)] := by
      rw [hcast]
      exact (Int.mod_modEq m (q : ℤ)).symm
    have hrR : r ∈ longCRTResidues P (longAllowedResidues Ω) := by
      rw [mem_longCRTResidues]
      refine ⟨hrlt, ?_⟩
      intro p hp
      rw [mem_longAllowedResidues]
      refine ⟨Nat.mod_lt _ (hprime p hp).pos, ?_⟩
      intro hrForbidden
      have hpdivNat : p ∣ q := prime_dvd_longSieveModulus hp
      have hpdivInt : (p : ℤ) ∣ (q : ℤ) := by exact_mod_cast hpdivNat
      have hlocal : m ≡ (r : ℤ) [ZMOD (p : ℤ)] := hmCong.of_dvd hpdivInt
      have hrmodZ : (r : ℤ) ≡ ((r % p : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
        exact Int.natCast_modEq_iff.mpr (by simp [Nat.ModEq])
      exact hm.2.2 p hp (r % p) hrForbidden (hlocal.trans hrmodZ)
    rw [longSiftedInterval, mem_longCRTIntervalSet]
    refine ⟨r, hrR, ?_⟩
    rw [mem_longResidueClass]
    exact ⟨hm.1, hm.2.1, hmCong⟩

/-- The finite Euler-product estimate stated directly for the forbidden-residue
filter. -/
theorem abs_directLongSiftedInterval_sub_density_main_le {a : ℤ} {N : ℕ}
    {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hcanonical : IsCanonicalResidueSystem P Ω) :
    |((directLongSiftedInterval a N P Ω).card : ℚ) -
      (N : ℚ) * longSieveDensityQ P Ω| ≤ longAllowedNu P Ω := by
  rw [← longSiftedInterval_eq_direct hprime hcanonical]
  exact abs_card_longSiftedInterval_sub_density_main_le hprime hcanonical

/-! ## Explicit real and filter-level wrappers -/

theorem longAllowedNu_le_modulus {P : Finset ℕ} {Ω : ℕ → Finset ℕ} :
    longAllowedNu P Ω ≤ longSieveModulus P := by
  simp only [longAllowedNu, longSieveModulus]
  gcongr with p hp
  exact Nat.sub_le p (Ω p).card

/-- Real-valued form of the exact finite estimate. -/
theorem abs_directLongSiftedInterval_sub_density_main_le_real {a : ℤ} {N : ℕ}
    {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hcanonical : IsCanonicalResidueSystem P Ω) :
    |((directLongSiftedInterval a N P Ω).card : ℝ) -
      (N : ℝ) * (longSieveDensityQ P Ω : ℝ)| ≤ longAllowedNu P Ω := by
  exact_mod_cast abs_directLongSiftedInterval_sub_density_main_le hprime hcanonical

/-- The finite estimate with the simpler product-modulus boundary term. -/
theorem abs_directLongSiftedInterval_sub_density_main_le_modulus {a : ℤ} {N : ℕ}
    {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hcanonical : IsCanonicalResidueSystem P Ω) :
    |((directLongSiftedInterval a N P Ω).card : ℝ) -
      (N : ℝ) * (longSieveDensityQ P Ω : ℝ)| ≤ longSieveModulus P := by
  exact (abs_directLongSiftedInterval_sub_density_main_le_real hprime hcanonical).trans
    (by exact_mod_cast (longAllowedNu_le_modulus (P := P) (Ω := Ω)))

/-- A natural-valued function is `N^(1/2+o(1))` in the explicit epsilon-power
sense used by the additive error below. -/
def HasSqrtSubpolynomialGrowth (f : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N in Filter.atTop,
      (f N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + ε)

/-- A fully quantified `N^(1/2+o(1))` consequence of the exact periodic
theorem.  The growth premise concerns only the explicit product modulus; it is
not a sieve estimate. -/
theorem long_interval_twoClass_of_modulus_sqrt_subpolynomial
    (a : ℕ → ℤ) (P : ℕ → Finset ℕ)
    (Ω : ℕ → ℕ → Finset ℕ)
    (hprime : ∀ N p, p ∈ P N → p.Prime)
    (hcanonical : ∀ N, IsCanonicalResidueSystem (P N) (Ω N))
    (hgrowth : HasSqrtSubpolynomialGrowth fun N ↦ longSieveModulus (P N)) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N in Filter.atTop,
        |((directLongSiftedInterval (a N) N (P N) (Ω N)).card : ℝ) -
          (N : ℝ) * (longSieveDensityQ (P N) (Ω N) : ℝ)| ≤
            (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  intro ε hε
  filter_upwards [hgrowth ε hε] with N hN
  exact (abs_directLongSiftedInterval_sub_density_main_le_modulus
    (hprime N) (hcanonical N)).trans hN

theorem longSieveDensityQ_nonneg {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hcanonical : IsCanonicalResidueSystem P Ω) :
    0 ≤ longSieveDensityQ P Ω := by
  apply Finset.prod_nonneg
  intro p hp
  apply sub_nonneg.mpr
  have hpQ : (0 : ℚ) < p := by exact_mod_cast (hprime p hp).pos
  apply (div_le_one hpQ).mpr
  have hc : (Ω p).card ≤ p := by
    simpa using Finset.card_le_card (hcanonical p hp)
  exact_mod_cast hc

/-- Paper-shaped finite estimate with an explicit exponentially decaying
relative allowance.  Under the stated numeric modulus bound, the relative
error is actually zero, so every positive exponential allowance is valid. -/
theorem long_interval_twoClass_explicit_relative_and_sqrt_error
    {a : ℤ} {N : ℕ} {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hcanonical : IsCanonicalResidueSystem P Ω)
    {β ε : ℝ} (hβ : 0 < β)
    (hmodulus : (longSieveModulus P : ℝ) ≤
      (N : ℝ) ^ ((1 : ℝ) / 2 + ε)) :
    |((directLongSiftedInterval a N P Ω).card : ℝ) -
      (N : ℝ) * (longSieveDensityQ P Ω : ℝ)| ≤
        (N : ℝ) * (longSieveDensityQ P Ω : ℝ) * Real.exp (-1 / β) +
          (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  have hfinite := abs_directLongSiftedInterval_sub_density_main_le_modulus
    (a := a) (N := N) hprime hcanonical
  have hmainNonneg :
      0 ≤ (N : ℝ) * (longSieveDensityQ P Ω : ℝ) * Real.exp (-1 / β) := by
    have hdQ := longSieveDensityQ_nonneg hprime hcanonical
    have hdR : 0 ≤ (longSieveDensityQ P Ω : ℝ) := by exact_mod_cast hdQ
    have harg : -1 / β = -(β⁻¹) := by
      field_simp [ne_of_gt hβ]
    rw [harg]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hdR) (Real.exp_nonneg _)
  exact hfinite.trans (hmodulus.trans (le_add_of_nonneg_left hmainNonneg))

/-! ## Finite Brun truncation interface -/

/-- An integer hits one selected local class at every prime in `P`. -/
def HitsEveryLongClass (P : Finset ℕ) (Ω : ℕ → Finset ℕ) (m : ℤ) : Prop :=
  ∀ p ∈ P, ∃ r ∈ Ω p, m ≡ (r : ℤ) [ZMOD (p : ℤ)]

/-- Direct semantic characterization of the simultaneous CRT-hit set. -/
theorem mem_longCRTIntervalSet_iff_hits {a : ℤ} {N : ℕ} {P : Finset ℕ}
    {Ω : ℕ → Finset ℕ} (hprime : ∀ p ∈ P, p.Prime)
    (hcanonical : IsCanonicalResidueSystem P Ω) {m : ℤ} :
    m ∈ longCRTIntervalSet a N P Ω ↔
      a ≤ m ∧ m < a + N ∧ HitsEveryLongClass P Ω m := by
  classical
  constructor
  · intro hm
    obtain ⟨r, hrR, hmr⟩ := mem_longCRTIntervalSet.mp hm
    have hmdata := mem_longResidueClass.mp hmr
    refine ⟨hmdata.1, hmdata.2.1, ?_⟩
    intro p hp
    let s := r % p
    have hs : s ∈ Ω p := (mem_longCRTResidues.mp hrR).2 p hp
    refine ⟨s, hs, ?_⟩
    have hpdivNat : p ∣ longSieveModulus P := prime_dvd_longSieveModulus hp
    have hpdivInt : (p : ℤ) ∣ (longSieveModulus P : ℤ) := by
      exact_mod_cast hpdivNat
    have hlocal : m ≡ (r : ℤ) [ZMOD (p : ℤ)] := hmdata.2.2.of_dvd hpdivInt
    have hrs : (r : ℤ) ≡ (s : ℤ) [ZMOD (p : ℤ)] := by
      exact Int.natCast_modEq_iff.mpr (by simp [s, Nat.ModEq])
    exact hlocal.trans hrs
  · rintro ⟨hma, hmb, hmhit⟩
    let q := longSieveModulus P
    have hq : 0 < q := longSieveModulus_pos hprime
    let z : ℤ := m % (q : ℤ)
    let r : ℕ := z.toNat
    have hqInt : (0 : ℤ) < q := by exact_mod_cast hq
    have hz0 : 0 ≤ z := Int.emod_nonneg m (ne_of_gt hqInt)
    have hzlt : z < (q : ℤ) := Int.emod_lt_of_pos m hqInt
    have hcast : (r : ℤ) = z := Int.toNat_of_nonneg hz0
    have hrlt : r < q := by
      rw [← Int.ofNat_lt, hcast]
      exact hzlt
    have hmCong : m ≡ (r : ℤ) [ZMOD (q : ℤ)] := by
      rw [hcast]
      exact (Int.mod_modEq m (q : ℤ)).symm
    have hrR : r ∈ longCRTResidues P Ω := by
      rw [mem_longCRTResidues]
      refine ⟨hrlt, ?_⟩
      intro p hp
      obtain ⟨s, hs, hms⟩ := hmhit p hp
      have hpdivNat : p ∣ q := prime_dvd_longSieveModulus hp
      have hpdivInt : (p : ℤ) ∣ (q : ℤ) := by exact_mod_cast hpdivNat
      have hrsZ : (r : ℤ) ≡ (s : ℤ) [ZMOD (p : ℤ)] :=
        (hmCong.of_dvd hpdivInt).symm.trans hms
      have hrs : r ≡ s [MOD p] := Int.natCast_modEq_iff.mp hrsZ
      have hslt : s < p := Finset.mem_range.mp (hcanonical p hp hs)
      have hrmod : r % p = s := by
        change r % p = s % p at hrs
        simpa [Nat.mod_eq_of_lt hslt] using hrs
      exact hrmod ▸ hs
    rw [mem_longCRTIntervalSet]
    refine ⟨r, hrR, ?_⟩
    rw [mem_longResidueClass]
    exact ⟨hma, hmb, hmCong⟩

/-- The primes whose forbidden set is hit by `m`. -/
def longBadPrimes (P : Finset ℕ) (Ω : ℕ → Finset ℕ) (m : ℤ) : Finset ℕ := by
  classical
  exact P.filter fun p ↦ ∃ r ∈ Ω p, m ≡ (r : ℤ) [ZMOD (p : ℤ)]

@[simp]
theorem mem_longBadPrimes {P : Finset ℕ} {Ω : ℕ → Finset ℕ} {m : ℤ} {p : ℕ} :
    p ∈ longBadPrimes P Ω m ↔
      p ∈ P ∧ ∃ r ∈ Ω p, m ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
  simp [longBadPrimes]

theorem longBadPrimes_subset (P : Finset ℕ) (Ω : ℕ → Finset ℕ) (m : ℤ) :
    longBadPrimes P Ω m ⊆ P := by
  intro p hp
  exact (mem_longBadPrimes.mp hp).1

theorem avoidsLongForbidden_iff_badPrimes_empty {P : Finset ℕ}
    {Ω : ℕ → Finset ℕ} {m : ℤ} :
    AvoidsLongForbidden P Ω m ↔ longBadPrimes P Ω m = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_longBadPrimes, not_and, not_exists]
  constructor
  · intro h p hp r hr
    exact h p hp r hr
  · intro h p hp r hr
    exact h p hp r hr

/-- Pointwise Brun truncation through order `K`. -/
def longBrunPoint (K : ℕ) (P : Finset ℕ) (Ω : ℕ → Finset ℕ) (m : ℤ) : ℤ :=
  ∑ k ∈ Finset.range (K + 1),
    (-1 : ℤ) ^ k * (longBadPrimes P Ω m).card.choose k

theorem longBrunPoint_of_badPrimes_empty {K : ℕ} {P : Finset ℕ}
    {Ω : ℕ → Finset ℕ} {m : ℤ} (hbad : longBadPrimes P Ω m = ∅) :
    longBrunPoint K P Ω m = 1 := by
  have hchoose (k : ℕ) : Nat.choose 0 k = if k = 0 then 1 else 0 := by
    cases k <;> simp [Nat.choose_zero_succ]
  simp only [longBrunPoint, hbad, Finset.card_empty, hchoose]
  simp

theorem longBrunPoint_of_badPrimes_nonempty {K : ℕ} {P : Finset ℕ}
    {Ω : ℕ → Finset ℕ} {m : ℤ} (hbad : (longBadPrimes P Ω m).Nonempty) :
    longBrunPoint K P Ω m =
      (-1 : ℤ) ^ K * ((longBadPrimes P Ω m).card - 1).choose K := by
  have hcard : (longBadPrimes P Ω m).card - 1 + 1 =
      (longBadPrimes P Ω m).card := by
    have := hbad.card_pos
    omega
  simpa only [longBrunPoint, hcard] using
    (Int.alternating_sum_range_choose_eq_choose
      (n := (longBadPrimes P Ω m).card - 1) (m := K))

theorem longBrunPoint_even_nonneg (K : ℕ) (P : Finset ℕ)
    (Ω : ℕ → Finset ℕ) (m : ℤ) :
    0 ≤ longBrunPoint (2 * K) P Ω m := by
  classical
  by_cases hbad : longBadPrimes P Ω m = ∅
  · rw [longBrunPoint_of_badPrimes_empty hbad]
    norm_num
  · rw [longBrunPoint_of_badPrimes_nonempty (Finset.nonempty_iff_ne_empty.mpr hbad),
      Even.neg_one_pow (by simp)]
    positivity

theorem longBrunPoint_odd_nonpos (K : ℕ) (P : Finset ℕ)
    (Ω : ℕ → Finset ℕ) (m : ℤ)
    (hbad : (longBadPrimes P Ω m).Nonempty) :
    longBrunPoint (2 * K + 1) P Ω m ≤ 0 := by
  rw [longBrunPoint_of_badPrimes_nonempty hbad,
    Odd.neg_one_pow (by simp)]
  simp

/-- Integer indicator of the literal sifted predicate. -/
def longSiftedIndicator (P : Finset ℕ) (Ω : ℕ → Finset ℕ) (m : ℤ) : ℤ := by
  classical
  exact if AvoidsLongForbidden P Ω m then 1 else 0

/-- Pointwise Bonferroni upper inequality. -/
theorem longSiftedIndicator_le_evenBrunPoint (K : ℕ) (P : Finset ℕ)
    (Ω : ℕ → Finset ℕ) (m : ℤ) :
    longSiftedIndicator P Ω m ≤ longBrunPoint (2 * K) P Ω m := by
  classical
  by_cases hav : AvoidsLongForbidden P Ω m
  · rw [longSiftedIndicator, if_pos hav, longBrunPoint_of_badPrimes_empty
      (avoidsLongForbidden_iff_badPrimes_empty.mp hav)]
  · rw [longSiftedIndicator, if_neg hav]
    exact longBrunPoint_even_nonneg K P Ω m

/-- Pointwise Bonferroni lower inequality. -/
theorem oddBrunPoint_le_longSiftedIndicator (K : ℕ) (P : Finset ℕ)
    (Ω : ℕ → Finset ℕ) (m : ℤ) :
    longBrunPoint (2 * K + 1) P Ω m ≤
      longSiftedIndicator P Ω m := by
  classical
  by_cases hav : AvoidsLongForbidden P Ω m
  · rw [longSiftedIndicator, if_pos hav, longBrunPoint_of_badPrimes_empty
      (avoidsLongForbidden_iff_badPrimes_empty.mp hav)]
  · rw [longSiftedIndicator, if_neg hav]
    exact longBrunPoint_odd_nonpos K P Ω m
      (Finset.nonempty_iff_ne_empty.mpr
        (mt avoidsLongForbidden_iff_badPrimes_empty.mpr hav))

/-- Sum of the pointwise Brun polynomial over the integer interval. -/
def longBrunAggregate (K : ℕ) (a : ℤ) (N : ℕ) (P : Finset ℕ)
    (Ω : ℕ → Finset ℕ) : ℤ :=
  ∑ m ∈ longIntegerInterval a N, longBrunPoint K P Ω m

theorem sum_longSiftedIndicator_eq_card (a : ℤ) (N : ℕ) (P : Finset ℕ)
    (Ω : ℕ → Finset ℕ) :
    (∑ m ∈ longIntegerInterval a N, longSiftedIndicator P Ω m) =
      ((directLongSiftedInterval a N P Ω).card : ℤ) := by
  classical
  simp only [longSiftedIndicator]
  rw [Finset.sum_boole]
  rfl

/-- Aggregate upper Bonferroni inequality. -/
theorem card_directLongSiftedInterval_le_evenBrunAggregate
    (K : ℕ) (a : ℤ) (N : ℕ) (P : Finset ℕ) (Ω : ℕ → Finset ℕ) :
    ((directLongSiftedInterval a N P Ω).card : ℤ) ≤
      longBrunAggregate (2 * K) a N P Ω := by
  rw [← sum_longSiftedIndicator_eq_card]
  apply Finset.sum_le_sum
  intro m hm
  exact longSiftedIndicator_le_evenBrunPoint K P Ω m

/-- Aggregate lower Bonferroni inequality. -/
theorem oddBrunAggregate_le_card_directLongSiftedInterval
    (K : ℕ) (a : ℤ) (N : ℕ) (P : Finset ℕ) (Ω : ℕ → Finset ℕ) :
    longBrunAggregate (2 * K + 1) a N P Ω ≤
      ((directLongSiftedInterval a N P Ω).card : ℤ) := by
  rw [← sum_longSiftedIndicator_eq_card]
  apply Finset.sum_le_sum
  intro m hm
  exact oddBrunPoint_le_longSiftedIndicator K P Ω m

/-- Double-counting identity: choosing `k` bad primes at each integer is the
same as summing the simultaneous-hit counts over all `k`-subsets. -/
theorem sum_choose_card_longBadPrimes_eq_sum_card_CRT
    (k : ℕ) (a : ℤ) (N : ℕ) {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hcanonical : IsCanonicalResidueSystem P Ω) :
    ∑ m ∈ longIntegerInterval a N, (longBadPrimes P Ω m).card.choose k =
      ∑ T ∈ P.powersetCard k, (longCRTIntervalSet a N T Ω).card := by
  classical
  have hfiber (m : ℤ) :
      (longBadPrimes P Ω m).card.choose k =
        ∑ T ∈ P.powersetCard k,
          if T ⊆ longBadPrimes P Ω m then 1 else 0 := by
    rw [← Finset.card_powersetCard]
    rw [Finset.sum_boole]
    apply congrArg Finset.card
    ext T
    rw [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTB, hTk⟩
      exact ⟨⟨hTB.trans (longBadPrimes_subset P Ω m), hTk⟩, hTB⟩
    · rintro ⟨⟨hTP, hTk⟩, hTB⟩
      exact ⟨hTB, hTk⟩
  simp_rw [hfiber]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.sum_boole]
  have hTdata := Finset.mem_powersetCard.mp hT
  have hprimeT : ∀ p ∈ T, p.Prime := by
    intro p hp
    exact hprime p (hTdata.1 hp)
  have hcanonicalT : IsCanonicalResidueSystem T Ω := by
    intro p hp
    exact hcanonical p (hTdata.1 hp)
  apply congrArg Finset.card
  ext m
  rw [Finset.mem_filter]
  rw [mem_longIntegerInterval, mem_longCRTIntervalSet_iff_hits hprimeT hcanonicalT]
  constructor
  · rintro ⟨hmI, hmT⟩
    refine ⟨hmI.1, hmI.2, ?_⟩
    intro p hp
    have hpbad := hmT hp
    exact (mem_longBadPrimes.mp hpbad).2
  · rintro ⟨hma, hmb, hmhit⟩
    refine ⟨⟨hma, hmb⟩, ?_⟩
    intro p hp
    rw [mem_longBadPrimes]
    exact ⟨hTdata.1 hp, hmhit p hp⟩

/-- The Brun truncation rewritten as alternating simultaneous-intersection
counts. -/
def longBrunIntersectionAggregate (K : ℕ) (a : ℤ) (N : ℕ)
    (P : Finset ℕ) (Ω : ℕ → Finset ℕ) : ℤ :=
  ∑ k ∈ Finset.range (K + 1),
    (-1 : ℤ) ^ k *
      ∑ T ∈ P.powersetCard k, ((longCRTIntervalSet a N T Ω).card : ℤ)

theorem longBrunAggregate_eq_intersectionAggregate
    (K : ℕ) (a : ℤ) (N : ℕ) {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hcanonical : IsCanonicalResidueSystem P Ω) :
    longBrunAggregate K a N P Ω = longBrunIntersectionAggregate K a N P Ω := by
  simp only [longBrunAggregate, longBrunPoint, longBrunIntersectionAggregate]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.mul_sum]
  congr 1
  norm_cast
  exact sum_choose_card_longBadPrimes_eq_sum_card_CRT
    k a N hprime hcanonical

/-- Truncated inclusion-exclusion main term with every intersection replaced by
its exact CRT density. -/
def longBrunMainQ (K N : ℕ) (P : Finset ℕ) (Ω : ℕ → Finset ℕ) : ℚ :=
  ∑ k ∈ Finset.range (K + 1),
    (-1 : ℚ) ^ k *
      ∑ T ∈ P.powersetCard k,
        (longSieveNu T Ω : ℚ) * (N : ℚ) / longSieveModulus T

/-- Sum of the explicit CRT remainders used through Brun order `K`. -/
def longBrunRemainderBudget (K : ℕ) (P : Finset ℕ)
    (Ω : ℕ → Finset ℕ) : ℕ :=
  ∑ k ∈ Finset.range (K + 1),
    ∑ T ∈ P.powersetCard k, longSieveNu T Ω

/-- Attaching the exact CRT interval count to finite Brun truncation costs at
most the sum of the individual `ν(q)` remainders. -/
theorem abs_longBrunAggregate_sub_main_le_budget
    (K : ℕ) (a : ℤ) (N : ℕ) {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hcanonical : IsCanonicalResidueSystem P Ω) :
    |(longBrunAggregate K a N P Ω : ℚ) - longBrunMainQ K N P Ω| ≤
      longBrunRemainderBudget K P Ω := by
  rw [longBrunAggregate_eq_intersectionAggregate K a N hprime hcanonical]
  simp only [longBrunIntersectionAggregate, longBrunMainQ,
    Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  have hrearrange :
      (∑ k ∈ Finset.range (K + 1),
          (-1 : ℚ) ^ k *
            ∑ T ∈ P.powersetCard k, ((longCRTIntervalSet a N T Ω).card : ℚ)) -
        ∑ k ∈ Finset.range (K + 1),
          (-1 : ℚ) ^ k *
            ∑ T ∈ P.powersetCard k,
              (longSieveNu T Ω : ℚ) * (N : ℚ) / longSieveModulus T =
      ∑ k ∈ Finset.range (K + 1),
        ∑ T ∈ P.powersetCard k,
          (-1 : ℚ) ^ k *
            (((longCRTIntervalSet a N T Ω).card : ℚ) -
              (longSieveNu T Ω : ℚ) * (N : ℚ) / longSieveModulus T) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hrearrange]
  calc
    |∑ k ∈ Finset.range (K + 1),
        ∑ T ∈ P.powersetCard k,
          (-1 : ℚ) ^ k *
            (((longCRTIntervalSet a N T Ω).card : ℚ) -
              (longSieveNu T Ω : ℚ) * (N : ℚ) / longSieveModulus T)| ≤
        ∑ k ∈ Finset.range (K + 1),
          |∑ T ∈ P.powersetCard k,
            (-1 : ℚ) ^ k *
              (((longCRTIntervalSet a N T Ω).card : ℚ) -
                (longSieveNu T Ω : ℚ) * (N : ℚ) / longSieveModulus T)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (K + 1),
        ∑ T ∈ P.powersetCard k,
          |(-1 : ℚ) ^ k *
            (((longCRTIntervalSet a N T Ω).card : ℚ) -
              (longSieveNu T Ω : ℚ) * (N : ℚ) / longSieveModulus T)| := by
      gcongr with k hk
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range (K + 1),
        ∑ T ∈ P.powersetCard k,
          |((longCRTIntervalSet a N T Ω).card : ℚ) -
            (longSieveNu T Ω : ℚ) * (N : ℚ) / longSieveModulus T| := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro T hT
      rw [abs_mul, abs_neg_one_pow, one_mul]
    _ ≤ ∑ k ∈ Finset.range (K + 1),
        ∑ T ∈ P.powersetCard k, (longSieveNu T Ω : ℚ) := by
      gcongr with k hk T hT
      have hTsub := (Finset.mem_powersetCard.mp hT).1
      exact abs_card_longCRTIntervalSet_sub_nu_main_le
        (a := a) (N := N) (P := T) (Ω := Ω)
          (fun p hp ↦ hprime p (hTsub hp))
          (fun p hp ↦ hcanonical p (hTsub hp))
    _ = longBrunRemainderBudget K P Ω := by
      simp only [longBrunRemainderBudget]
      norm_cast

theorem longSieveNu_le_two_pow_card {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (htwo : ∀ p ∈ P, (Ω p).card ≤ 2) :
    longSieveNu P Ω ≤ 2 ^ P.card := by
  simp only [longSieveNu]
  calc
    ∏ p ∈ P, (Ω p).card ≤ ∏ _p ∈ P, 2 := by
      gcongr with p hp
      exact htwo p hp
    _ = 2 ^ P.card := by simp

/-- Purely combinatorial upper bound for the total CRT remainder accumulated
through Brun order `K` in a two-class system. -/
theorem longBrunRemainderBudget_le_card_mul_pow {K : ℕ} {P : Finset ℕ}
    {Ω : ℕ → Finset ℕ} (htwo : ∀ p ∈ P, (Ω p).card ≤ 2) :
    longBrunRemainderBudget K P Ω ≤
      (K + 1) * (P.card * 2 + 1) ^ K := by
  simp only [longBrunRemainderBudget]
  calc
    ∑ k ∈ Finset.range (K + 1),
        ∑ T ∈ P.powersetCard k, longSieveNu T Ω ≤
      ∑ k ∈ Finset.range (K + 1),
        P.card.choose k * 2 ^ k := by
      gcongr with k hk
      calc
        ∑ T ∈ P.powersetCard k, longSieveNu T Ω ≤
            ∑ _T ∈ P.powersetCard k, 2 ^ k := by
          gcongr with T hT
          have hTdata := Finset.mem_powersetCard.mp hT
          calc
            longSieveNu T Ω ≤ 2 ^ T.card :=
              longSieveNu_le_two_pow_card
                (fun p hp ↦ htwo p (hTdata.1 hp))
            _ = 2 ^ k := by rw [hTdata.2]
        _ = P.card.choose k * 2 ^ k := by
          rw [Finset.sum_const_nat (m := 2 ^ k) (fun _ _ ↦ rfl),
            Finset.card_powersetCard]
    _ ≤ ∑ _k ∈ Finset.range (K + 1), (P.card * 2 + 1) ^ K := by
      gcongr with k hk
      have hkK : k ≤ K := by
        simp only [Finset.mem_range] at hk
        omega
      calc
        P.card.choose k * 2 ^ k ≤ P.card ^ k * 2 ^ k := by
          gcongr
          exact Nat.choose_le_pow P.card k
        _ = (P.card * 2) ^ k := by rw [mul_pow]
        _ ≤ (P.card * 2 + 1) ^ k := by
          exact Nat.pow_le_pow_left (by omega) k
        _ ≤ (P.card * 2 + 1) ^ K := by
          exact Nat.pow_le_pow_right (by omega) hkK
    _ = (K + 1) * (P.card * 2 + 1) ^ K := by simp

/-- Completely explicit finite upper Brun sieve: an even truncation main term
plus the accumulated CRT endpoint budget. -/
theorem card_directLongSiftedInterval_le_evenBrunMain_add_budget
    (K : ℕ) (a : ℤ) (N : ℕ) {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hcanonical : IsCanonicalResidueSystem P Ω) :
    ((directLongSiftedInterval a N P Ω).card : ℚ) ≤
      longBrunMainQ (2 * K) N P Ω + longBrunRemainderBudget (2 * K) P Ω := by
  have hsand := card_directLongSiftedInterval_le_evenBrunAggregate K a N P Ω
  have hsandQ : ((directLongSiftedInterval a N P Ω).card : ℚ) ≤
      (longBrunAggregate (2 * K) a N P Ω : ℚ) := by
    exact_mod_cast hsand
  have herr := abs_longBrunAggregate_sub_main_le_budget
    (2 * K) a N hprime hcanonical
  have hu :
      (longBrunAggregate (2 * K) a N P Ω : ℚ) - longBrunMainQ (2 * K) N P Ω ≤
        longBrunRemainderBudget (2 * K) P Ω :=
    (le_abs_self _).trans herr
  linarith

/-- Completely explicit finite lower Brun sieve: an odd truncation main term
minus the accumulated CRT endpoint budget. -/
theorem oddBrunMain_sub_budget_le_card_directLongSiftedInterval
    (K : ℕ) (a : ℤ) (N : ℕ) {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hcanonical : IsCanonicalResidueSystem P Ω) :
    longBrunMainQ (2 * K + 1) N P Ω - longBrunRemainderBudget (2 * K + 1) P Ω ≤
      ((directLongSiftedInterval a N P Ω).card : ℚ) := by
  have hsand := oddBrunAggregate_le_card_directLongSiftedInterval K a N P Ω
  have hsandQ : (longBrunAggregate (2 * K + 1) a N P Ω : ℚ) ≤
      ((directLongSiftedInterval a N P Ω).card : ℚ) := by
    exact_mod_cast hsand
  have herr := abs_longBrunAggregate_sub_main_le_budget
    (2 * K + 1) a N hprime hcanonical
  have hl :
      -(longBrunRemainderBudget (2 * K + 1) P Ω : ℚ) ≤
        (longBrunAggregate (2 * K + 1) a N P Ω : ℚ) -
          longBrunMainQ (2 * K + 1) N P Ω :=
    (abs_le.mp herr).1
  linarith

/-! ### Divisor-sum control for level-supported sieve weights -/

/-- Distinct finite sets of primes have distinct products.  This is the finite
unique-factorisation fact used to reindex a sum over squarefree sieve moduli as
a sum over natural numbers. -/
theorem longSieveModulus_injective_on_powerset {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) :
    Set.InjOn longSieveModulus (P.powerset : Set (Finset ℕ)) := by
  intro T hT U hU hTU
  have hTprime : ∀ p ∈ T, p.Prime := by
    intro p hp
    exact hprime p (Finset.mem_powerset.mp hT hp)
  have hUprime : ∀ p ∈ U, p.Prime := by
    intro p hp
    exact hprime p (Finset.mem_powerset.mp hU hp)
  calc
    T = Nat.primeFactors (longSieveModulus T) := by
      rw [longSieveModulus, Nat.primeFactors_prod hTprime]
    _ = Nat.primeFactors (longSieveModulus U) := by rw [hTU]
    _ = U := by rw [longSieveModulus, Nat.primeFactors_prod hUprime]

/-- A squarefree product of `k` distinct primes has exactly `2^k` positive
divisors. -/
theorem card_divisors_longSieveModulus {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) :
    (longSieveModulus P).divisors.card = 2 ^ P.card := by
  have hpos := longSieveModulus_pos hprime
  have hsquare : Squarefree (longSieveModulus P) := by
    rw [longSieveModulus]
    refine Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq ↦ ?_) (fun p hp ↦ (hprime p hp).squarefree)
    simp only [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  rw [Nat.card_divisors hpos.ne', longSieveModulus,
    Nat.primeFactors_prod hprime]
  calc
    ∏ p ∈ P, ((∏ q ∈ P, q).factorization p + 1) =
        ∏ _p ∈ P, 2 := by
      apply Finset.prod_congr rfl
      intro p hp
      have hsquare' : Squarefree (∏ q ∈ P, q) := by
        simpa [longSieveModulus] using hsquare
      have hpdiv : p ∣ ∏ q ∈ P, q := by
        simpa only [id_eq] using (Finset.dvd_prod_of_mem id hp)
      have hfac := Nat.factorization_eq_one_of_squarefree hsquare'
        (hprime p hp) hpdiv
      omega
    _ = 2 ^ P.card := by simp

/-- The exact hyperbola identity for the summatory divisor-counting function,
written without arithmetic-function notation. -/
theorem sum_card_divisors_Ioc_eq_sum_div (D : ℕ) :
    ∑ d ∈ Finset.Ioc 0 D, d.divisors.card =
      ∑ d ∈ Finset.Ioc 0 D, D / d := by
  rw [← ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  exact (ArithmeticFunction.sigma_zero_apply d).symm

/-- A concrete real bound for the summatory divisor function.  This is the
source of the harmless logarithm in the accumulated CRT endpoint error. -/
theorem cast_sum_card_divisors_Ioc_le_mul_harmonic (D : ℕ) :
    ((∑ d ∈ Finset.Ioc 0 D, d.divisors.card : ℕ) : ℝ) ≤
      (D : ℝ) * (harmonic D : ℝ) := by
  rw [sum_card_divisors_Ioc_eq_sum_div, Nat.cast_sum]
  calc
    ∑ d ∈ Finset.Ioc 0 D, ((D / d : ℕ) : ℝ) ≤
        ∑ d ∈ Finset.Ioc 0 D, (D : ℝ) * (d : ℝ)⁻¹ := by
      gcongr with d hd
      simpa [div_eq_mul_inv] using (Nat.cast_div_le :
        ((D / d : ℕ) : ℝ) ≤ (D : ℝ) / (d : ℝ))
    _ = (D : ℝ) * ∑ d ∈ Finset.Ioc 0 D, (d : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
    _ = (D : ℝ) * (harmonic D : ℝ) := by
      have hsets : Finset.Ioc 0 D = Finset.Icc 1 D := by
        ext d
        simp
        omega
      rw [hsets]
      simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
        Rat.cast_natCast]

/-- The logarithmic version of `cast_sum_card_divisors_Ioc_le_mul_harmonic`.
It is stated over `ℝ`, matching the filter-level square-root error estimates. -/
theorem cast_sum_card_divisors_Ioc_le_mul_one_add_log (D : ℕ) :
    ((∑ d ∈ Finset.Ioc 0 D, d.divisors.card : ℕ) : ℝ) ≤
      (D : ℝ) * (1 + Real.log D) := by
  calc
    ((∑ d ∈ Finset.Ioc 0 D, d.divisors.card : ℕ) : ℝ) ≤
        (D : ℝ) * (harmonic D : ℝ) :=
      cast_sum_card_divisors_Ioc_le_mul_harmonic D
    _ ≤ (D : ℝ) * (1 + Real.log D) := by
      gcongr
      exact harmonic_le_one_add_log D

/-- At a square-root distribution level the divisor endpoint budget has an
explicit epsilon-power envelope.  This is a finite, quantified version of
`N^(1/2+o(1))`; no asymptotic notation is hidden in the statement. -/
theorem cast_sum_card_divisors_Ioc_sqrt_level_bound
    {N D : ℕ} (hD : 1 ≤ D) (hlevel : D ≤ Nat.sqrt N)
    {ε : ℝ} (hε : 0 < ε) :
    ((∑ d ∈ Finset.Ioc 0 D, d.divisors.card : ℕ) : ℝ) ≤
      Real.sqrt N * (1 + (Real.sqrt N) ^ ε / ε) := by
  have hcast : (D : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast hlevel
  have hDreal : (D : ℝ) ≤ Real.sqrt N :=
    hcast.trans Real.nat_sqrt_le_real_sqrt
  have hsqrt0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hD0 : (0 : ℝ) ≤ D := by positivity
  have hlog := Real.log_natCast_le_rpow_div D hε
  have hrpow : (D : ℝ) ^ ε ≤ (Real.sqrt N) ^ ε :=
    Real.rpow_le_rpow hD0 hDreal hε.le
  calc
    ((∑ d ∈ Finset.Ioc 0 D, d.divisors.card : ℕ) : ℝ) ≤
        (D : ℝ) * (1 + Real.log D) :=
      cast_sum_card_divisors_Ioc_le_mul_one_add_log D
    _ ≤ (D : ℝ) * (1 + (D : ℝ) ^ ε / ε) := by
      gcongr
    _ ≤ Real.sqrt N * (1 + (Real.sqrt N) ^ ε / ε) := by
      have hright : 0 ≤ 1 + (Real.sqrt N) ^ ε / ε := by positivity
      calc
        (D : ℝ) * (1 + (D : ℝ) ^ ε / ε) ≤
            (D : ℝ) * (1 + (Real.sqrt N) ^ ε / ε) := by
          gcongr
        _ ≤ Real.sqrt N * (1 + (Real.sqrt N) ^ ε / ε) :=
          mul_le_mul_of_nonneg_right hDreal hright

/-! ### Generic level-supported weighted sieve -/

/-- A finite weighted combination of the exact intersection counts.  Classical
upper and lower sieve weights are special cases of `λ`. -/
def longWeightedAggregateQ (w : Finset ℕ → ℚ) (a : ℤ) (N : ℕ)
    (P : Finset ℕ) (Ω : ℕ → Finset ℕ) : ℚ :=
  ∑ T ∈ P.powerset, w T * (longCRTIntervalSet a N T Ω).card

/-- The corresponding weighted density main term. -/
def longWeightedMainQ (w : Finset ℕ → ℚ) (N : ℕ)
    (P : Finset ℕ) (Ω : ℕ → Finset ℕ) : ℚ :=
  ∑ T ∈ P.powerset,
    w T * ((longSieveNu T Ω : ℚ) * (N : ℚ) / longSieveModulus T)

/-- The weighted local density, with the interval length factored out. -/
def longWeightedDensityQ (w : Finset ℕ → ℚ)
    (P : Finset ℕ) (Ω : ℕ → Finset ℕ) : ℚ :=
  ∑ T ∈ P.powerset,
    w T * (longSieveNu T Ω : ℚ) / longSieveModulus T

theorem longWeightedMainQ_eq_mul_density (w : Finset ℕ → ℚ)
    (N : ℕ) (P : Finset ℕ) (Ω : ℕ → Finset ℕ) :
    longWeightedMainQ w N P Ω =
      (N : ℚ) * longWeightedDensityQ w P Ω := by
  simp only [longWeightedMainQ, longWeightedDensityQ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  ring

/-- The sum of the individual CRT endpoint budgets after applying weights. -/
def longWeightedRemainderBudgetQ (w : Finset ℕ → ℚ)
    (P : Finset ℕ) (Ω : ℕ → Finset ℕ) : ℚ :=
  ∑ T ∈ P.powerset, |w T| * longSieveNu T Ω

/-- A weight is supported at level `D` when it vanishes on every squarefree
prime product exceeding `D`. -/
def IsLongLevelSupported (D : ℕ) (P : Finset ℕ)
    (w : Finset ℕ → ℚ) : Prop :=
  ∀ T ∈ P.powerset, D < longSieveModulus T → w T = 0

/-- Unit-boundedness of finite sieve weights.  Rosser weights take values in
`{-1,0,1}`, so this is their exact analytic requirement for CRT errors. -/
def IsLongUnitBounded (P : Finset ℕ) (w : Finset ℕ → ℚ) : Prop :=
  ∀ T ∈ P.powerset, |w T| ≤ 1

/-- The pointwise divisor sum associated to a finite squarefree weight. -/
def longWeightedPointQ (w : Finset ℕ → ℚ) (P : Finset ℕ)
    (Ω : ℕ → Finset ℕ) (m : ℤ) : ℚ :=
  ∑ T ∈ (longBadPrimes P Ω m).powerset, w T

/-- A lower combinatorial sieve weight, stated on every possible set of bad
primes. -/
def IsLongLowerSieveWeight (P : Finset ℕ) (w : Finset ℕ → ℚ) : Prop :=
  ∀ B ⊆ P, ∑ T ∈ B.powerset, w T ≤ if B = ∅ then 1 else 0

/-- An upper combinatorial sieve weight, stated on every possible set of bad
primes. -/
def IsLongUpperSieveWeight (P : Finset ℕ) (w : Finset ℕ → ℚ) : Prop :=
  ∀ B ⊆ P, (if B = ∅ then 1 else 0) ≤ ∑ T ∈ B.powerset, w T

theorem longWeightedPointQ_le_indicator {P : Finset ℕ}
    {w : Finset ℕ → ℚ} (hweight : IsLongLowerSieveWeight P w)
    (Ω : ℕ → Finset ℕ) (m : ℤ) :
    longWeightedPointQ w P Ω m ≤ (longSiftedIndicator P Ω m : ℚ) := by
  classical
  have h := hweight (longBadPrimes P Ω m) (longBadPrimes_subset P Ω m)
  simpa only [longWeightedPointQ, longSiftedIndicator,
    ← avoidsLongForbidden_iff_badPrimes_empty, Int.cast_ite,
    Int.cast_one, Int.cast_zero] using h

theorem indicator_le_longWeightedPointQ {P : Finset ℕ}
    {w : Finset ℕ → ℚ} (hweight : IsLongUpperSieveWeight P w)
    (Ω : ℕ → Finset ℕ) (m : ℤ) :
    (longSiftedIndicator P Ω m : ℚ) ≤ longWeightedPointQ w P Ω m := by
  classical
  have h := hweight (longBadPrimes P Ω m) (longBadPrimes_subset P Ω m)
  simpa only [longWeightedPointQ, longSiftedIndicator,
    ← avoidsLongForbidden_iff_badPrimes_empty, Int.cast_ite,
    Int.cast_one, Int.cast_zero] using h

private theorem filter_interval_subset_badPrimes_eq_CRT
    (a : ℤ) (N : ℕ) {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    {T : Finset ℕ} (hTP : T ⊆ P)
    (hprime : ∀ p ∈ P, p.Prime)
    (hcanonical : IsCanonicalResidueSystem P Ω) :
    (longIntegerInterval a N).filter
        (fun m ↦ T ⊆ longBadPrimes P Ω m) =
      longCRTIntervalSet a N T Ω := by
  have hprimeT : ∀ p ∈ T, p.Prime := by
    intro p hp
    exact hprime p (hTP hp)
  have hcanonicalT : IsCanonicalResidueSystem T Ω := by
    intro p hp
    exact hcanonical p (hTP hp)
  ext m
  rw [Finset.mem_filter, mem_longIntegerInterval,
    mem_longCRTIntervalSet_iff_hits hprimeT hcanonicalT]
  constructor
  · rintro ⟨hmI, hmT⟩
    refine ⟨hmI.1, hmI.2, ?_⟩
    intro p hp
    exact (mem_longBadPrimes.mp (hmT hp)).2
  · rintro ⟨hma, hmb, hmhit⟩
    refine ⟨⟨hma, hmb⟩, ?_⟩
    intro p hp
    rw [mem_longBadPrimes]
    exact ⟨hTP hp, hmhit p hp⟩

/-- Exact weighted double counting: summing the pointwise divisor polynomial
over the interval equals the same weights applied to the CRT intersections. -/
theorem sum_longWeightedPointQ_eq_longWeightedAggregateQ
    (w : Finset ℕ → ℚ) (a : ℤ) (N : ℕ) {P : Finset ℕ}
    {Ω : ℕ → Finset ℕ} (hprime : ∀ p ∈ P, p.Prime)
    (hcanonical : IsCanonicalResidueSystem P Ω) :
    ∑ m ∈ longIntegerInterval a N, longWeightedPointQ w P Ω m =
      longWeightedAggregateQ w a N P Ω := by
  classical
  have hpoint (m : ℤ) : longWeightedPointQ w P Ω m =
      ∑ T ∈ P.powerset,
        if T ⊆ longBadPrimes P Ω m then w T else 0 := by
    simp only [longWeightedPointQ]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext T
      simp only [Finset.mem_powerset, Finset.mem_filter]
      constructor
      · intro hTB
        exact ⟨hTB.trans (longBadPrimes_subset P Ω m), hTB⟩
      · exact fun h ↦ h.2
    · intro T hT
      rfl
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  simp only [longWeightedAggregateQ]
  apply Finset.sum_congr rfl
  intro T hT
  have hTP := Finset.mem_powerset.mp hT
  calc
    ∑ m ∈ longIntegerInterval a N,
        (if T ⊆ longBadPrimes P Ω m then w T else 0) =
        ∑ m ∈ (longIntegerInterval a N).filter
          (fun m ↦ T ⊆ longBadPrimes P Ω m), w T := by
      rw [Finset.sum_filter]
    _ = ((longIntegerInterval a N).filter
          (fun m ↦ T ⊆ longBadPrimes P Ω m)).card * w T := by
      simp
    _ = w T * (longCRTIntervalSet a N T Ω).card := by
      rw [filter_interval_subset_badPrimes_eq_CRT a N hTP hprime hcanonical]
      ring

/-- A lower sieve weight gives a lower bound for the literal sifted count. -/
theorem longWeightedAggregateQ_le_card
    (w : Finset ℕ → ℚ) (a : ℤ) (N : ℕ) {P : Finset ℕ}
    {Ω : ℕ → Finset ℕ} (hprime : ∀ p ∈ P, p.Prime)
    (hcanonical : IsCanonicalResidueSystem P Ω)
    (hweight : IsLongLowerSieveWeight P w) :
    longWeightedAggregateQ w a N P Ω ≤
      ((directLongSiftedInterval a N P Ω).card : ℚ) := by
  rw [← sum_longWeightedPointQ_eq_longWeightedAggregateQ
    w a N hprime hcanonical]
  have hcard : ((directLongSiftedInterval a N P Ω).card : ℚ) =
      ∑ m ∈ longIntegerInterval a N, (longSiftedIndicator P Ω m : ℚ) := by
    exact_mod_cast (sum_longSiftedIndicator_eq_card a N P Ω).symm
  rw [hcard]
  apply Finset.sum_le_sum
  intro m hm
  exact longWeightedPointQ_le_indicator hweight Ω m

/-- An upper sieve weight gives an upper bound for the literal sifted count. -/
theorem card_le_longWeightedAggregateQ
    (w : Finset ℕ → ℚ) (a : ℤ) (N : ℕ) {P : Finset ℕ}
    {Ω : ℕ → Finset ℕ} (hprime : ∀ p ∈ P, p.Prime)
    (hcanonical : IsCanonicalResidueSystem P Ω)
    (hweight : IsLongUpperSieveWeight P w) :
    ((directLongSiftedInterval a N P Ω).card : ℚ) ≤
      longWeightedAggregateQ w a N P Ω := by
  rw [← sum_longWeightedPointQ_eq_longWeightedAggregateQ
    w a N hprime hcanonical]
  have hcard : ((directLongSiftedInterval a N P Ω).card : ℚ) =
      ∑ m ∈ longIntegerInterval a N, (longSiftedIndicator P Ω m : ℚ) := by
    exact_mod_cast (sum_longSiftedIndicator_eq_card a N P Ω).symm
  rw [hcard]
  apply Finset.sum_le_sum
  intro m hm
  exact indicator_le_longWeightedPointQ hweight Ω m

/-- Any finite weights inherit the sum of the exact one-class CRT discrepancy
bounds.  This theorem isolates all interval endpoint arithmetic from the
fundamental-lemma analysis of the weights. -/
theorem abs_longWeightedAggregateQ_sub_main_le_budget
    (w : Finset ℕ → ℚ) (a : ℤ) (N : ℕ) {P : Finset ℕ}
    {Ω : ℕ → Finset ℕ} (hprime : ∀ p ∈ P, p.Prime)
    (hcanonical : IsCanonicalResidueSystem P Ω) :
    |longWeightedAggregateQ w a N P Ω - longWeightedMainQ w N P Ω| ≤
      longWeightedRemainderBudgetQ w P Ω := by
  simp only [longWeightedAggregateQ, longWeightedMainQ,
    longWeightedRemainderBudgetQ]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ T ∈ P.powerset,
        (w T * (longCRTIntervalSet a N T Ω).card -
          w T * ((longSieveNu T Ω : ℚ) * (N : ℚ) /
            longSieveModulus T))| =
        |∑ T ∈ P.powerset,
          w T * (((longCRTIntervalSet a N T Ω).card : ℚ) -
            (longSieveNu T Ω : ℚ) * (N : ℚ) /
              longSieveModulus T)| := by
      congr 1
      apply Finset.sum_congr rfl
      intro T hT
      ring
    _ ≤ ∑ T ∈ P.powerset,
        |w T * (((longCRTIntervalSet a N T Ω).card : ℚ) -
          (longSieveNu T Ω : ℚ) * (N : ℚ) /
            longSieveModulus T)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ T ∈ P.powerset,
        |w T| * |((longCRTIntervalSet a N T Ω).card : ℚ) -
          (longSieveNu T Ω : ℚ) * (N : ℚ) /
            longSieveModulus T| := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [abs_mul]
    _ ≤ ∑ T ∈ P.powerset, |w T| * longSieveNu T Ω := by
      gcongr with T hT
      have hTsub := Finset.mem_powerset.mp hT
      exact abs_card_longCRTIntervalSet_sub_nu_main_le
        (a := a) (N := N) (P := T) (Ω := Ω)
          (fun p hp ↦ hprime p (hTsub hp))
          (fun p hp ↦ hcanonical p (hTsub hp))

/-- Under two-class local data, the endpoint budget of any unit-bounded level
`D` weight is at most the summatory divisor function through `D`. -/
theorem longWeightedRemainderBudgetQ_le_sum_card_divisors
    (D : ℕ) {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    {w : Finset ℕ → ℚ} (hprime : ∀ p ∈ P, p.Prime)
    (htwo : ∀ p ∈ P, (Ω p).card ≤ 2)
    (hunit : IsLongUnitBounded P w)
    (hsupport : IsLongLevelSupported D P w) :
    longWeightedRemainderBudgetQ w P Ω ≤
      ((∑ d ∈ Finset.Ioc 0 D, d.divisors.card : ℕ) : ℚ) := by
  let S : Finset (Finset ℕ) :=
    P.powerset.filter fun T ↦ longSieveModulus T ≤ D
  have hbudgetSupport : longWeightedRemainderBudgetQ w P Ω =
      ∑ T ∈ S, |w T| * longSieveNu T Ω := by
    simp only [longWeightedRemainderBudgetQ, S, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro T hT
    by_cases hTD : longSieveModulus T ≤ D
    · simp [hTD]
    · have hw : w T = 0 := hsupport T hT (by omega)
      simp [hTD, hw]
  rw [hbudgetSupport]
  calc
    ∑ T ∈ S, |w T| * longSieveNu T Ω ≤
        ∑ T ∈ S, (longSieveNu T Ω : ℚ) := by
      gcongr with T hT
      have hTP : T ∈ P.powerset :=
        (Finset.mem_filter.mp hT).1
      have hnu : (0 : ℚ) ≤ longSieveNu T Ω := by positivity
      nlinarith [hunit T hTP]
    _ ≤ ∑ T ∈ S, ((longSieveModulus T).divisors.card : ℚ) := by
      gcongr with T hT
      have hTP : T ⊆ P := Finset.mem_powerset.mp
        (Finset.mem_filter.mp hT).1
      have hTprime : ∀ p ∈ T, p.Prime := by
        intro p hp
        exact hprime p (hTP hp)
      have hTtwo : ∀ p ∈ T, (Ω p).card ≤ 2 := by
        intro p hp
        exact htwo p (hTP hp)
      calc
        longSieveNu T Ω ≤ 2 ^ T.card :=
          longSieveNu_le_two_pow_card hTtwo
        _ = (longSieveModulus T).divisors.card :=
          (card_divisors_longSieveModulus hTprime).symm
    _ = ((∑ T ∈ S, (longSieveModulus T).divisors.card : ℕ) : ℚ) := by
      norm_cast
    _ ≤ ((∑ d ∈ Finset.Ioc 0 D, d.divisors.card : ℕ) : ℚ) := by
      norm_cast
      have hinj : Set.InjOn longSieveModulus (S : Set (Finset ℕ)) := by
        apply (longSieveModulus_injective_on_powerset hprime).mono
        intro T hT
        exact (Finset.mem_filter.mp hT).1
      have himage : S.image longSieveModulus ⊆ Finset.Ioc 0 D := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
        have hTP : T ⊆ P := Finset.mem_powerset.mp
          (Finset.mem_filter.mp hT).1
        exact Finset.mem_Ioc.mpr
          ⟨longSieveModulus_pos (fun p hp ↦ hprime p (hTP hp)),
            (Finset.mem_filter.mp hT).2⟩
      calc
        ∑ T ∈ S, (longSieveModulus T).divisors.card =
            ∑ d ∈ S.image longSieveModulus, d.divisors.card := by
          symm
          exact Finset.sum_image hinj
        _ ≤ ∑ d ∈ Finset.Ioc 0 D, d.divisors.card :=
          Finset.sum_le_sum_of_subset himage

/-- Concrete logarithmic CRT budget for all unit-bounded weights supported at
level `D`.  In a beta sieve one takes `D` just below `N^(1/2)`. -/
theorem cast_longWeightedRemainderBudgetQ_le_mul_one_add_log
    (D : ℕ) {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    {w : Finset ℕ → ℚ} (hprime : ∀ p ∈ P, p.Prime)
    (htwo : ∀ p ∈ P, (Ω p).card ≤ 2)
    (hunit : IsLongUnitBounded P w)
    (hsupport : IsLongLevelSupported D P w) :
    (longWeightedRemainderBudgetQ w P Ω : ℝ) ≤
      (D : ℝ) * (1 + Real.log D) := by
  calc
    (longWeightedRemainderBudgetQ w P Ω : ℝ) ≤
        ((∑ d ∈ Finset.Ioc 0 D, d.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast longWeightedRemainderBudgetQ_le_sum_card_divisors
        D hprime htwo hunit hsupport
    _ ≤ (D : ℝ) * (1 + Real.log D) :=
      cast_sum_card_divisors_Ioc_le_mul_one_add_log D

/-! ### Finite Rosser combinatorics -/

/-- Whether every nonempty tail of the decreasing enumeration of `T` passes
the Boolean Rosser prefix rule `rho`. -/
def longPrefixAllowed (rho : Finset ℕ → Bool)
    (T : Finset ℕ) : Bool :=
  if h : T.Nonempty then
    rho T && longPrefixAllowed rho (T.erase (T.min' h))
  else true
termination_by T.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (T.min'_mem h)

@[simp] private theorem longPrefixAllowed_empty
    (rho : Finset ℕ → Bool) : longPrefixAllowed rho ∅ = true := by
  simp [longPrefixAllowed]

private theorem longPrefixAllowed_insert_min (rho : Finset ℕ → Bool)
    {b : ℕ} {U : Finset ℕ} (hb : b ∉ U)
    (hmin : ∀ u ∈ U, b ≤ u) :
    longPrefixAllowed rho (insert b U) =
      (rho (insert b U) && longPrefixAllowed rho U) := by
  have hne : (insert b U).Nonempty := Finset.insert_nonempty b U
  have hmin' : (insert b U).min' hne = b := by
    rw [Finset.min'_eq_iff]
    exact ⟨Finset.mem_insert_self b U, by
      intro u hu
      rw [Finset.mem_insert] at hu
      rcases hu with rfl | hu
      · exact le_rfl
      · exact hmin u hu⟩
  rw [longPrefixAllowed]
  simp only [dif_pos hne, hmin', Finset.erase_insert hb]

private def longPrefixWeight (rho : Finset ℕ → Bool)
    (T : Finset ℕ) : ℚ :=
  if longPrefixAllowed rho T then (-1 : ℚ) ^ T.card else 0

@[simp] private theorem longPrefixWeight_empty {rho : Finset ℕ → Bool} :
    longPrefixWeight rho ∅ = 1 := by
  simp [longPrefixWeight]

private theorem longPrefixWeight_insert_min (rho : Finset ℕ → Bool)
    {b : ℕ} {U : Finset ℕ} (hb : b ∉ U)
    (hmin : ∀ u ∈ U, b ≤ u) :
    longPrefixWeight rho (insert b U) =
      if rho (insert b U) then -longPrefixWeight rho U else 0 := by
  rw [longPrefixWeight, longPrefixAllowed_insert_min rho hb hmin]
  by_cases htop : rho (insert b U)
  · by_cases htail : longPrefixAllowed rho U
    · simp [htop, htail, longPrefixWeight,
        Finset.card_insert_of_notMem hb, pow_succ]
    · simp [htop, htail, longPrefixWeight]
  · simp [htop]

private theorem sum_longPrefixWeight_insert_min (rho : Finset ℕ → Bool)
    {b : ℕ} {U : Finset ℕ} (hb : b ∉ U)
    (hmin : ∀ u ∈ U, b ≤ u) :
    ∑ T ∈ (insert b U).powerset, longPrefixWeight rho T =
      ∑ T ∈ U.powerset,
        if rho (insert b T) then 0 else longPrefixWeight rho T := by
  rw [Finset.sum_powerset_insert hb, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hTU := Finset.mem_powerset.mp hT
  rw [longPrefixWeight_insert_min rho
    (Finset.notMem_mono hTU hb) (fun u hu ↦ hmin u (hTU hu))]
  by_cases hrho : rho (insert b T)
  · simp [hrho]
  · simp [hrho]

/-- The parity at which a Rosser prefix is stopped: odd for the upper weight
and even for the lower weight. -/
def longAlternatingParity (upper : Bool)
    (T : Finset ℕ) : Bool :=
  decide (T.card % 2 = if upper then 1 else 0)

/-- Boolean Rosser continuation rule.  It rejects exactly the prefixes at
which `cut` holds and the parity matches the selected upper/lower weight. -/
def longRosserRho (upper : Bool) (cut : Finset ℕ → Bool)
    (T : Finset ℕ) : Bool :=
  !(cut T && longAlternatingParity upper T)

/-- Rosser's parity-prefix weight associated to an arbitrary Boolean cutoff.
The flag `true` gives the upper weight and `false` the lower weight. -/
def longRosserWeight (upper : Bool) (cut : Finset ℕ → Bool)
    (T : Finset ℕ) : ℚ :=
  longPrefixWeight (longRosserRho upper cut) T

/-- Every finite Rosser parity-prefix weight takes values in `{-1,0,1}`. -/
theorem longRosserWeight_unit (upper : Bool) (cut : Finset ℕ → Bool)
    (P : Finset ℕ) : IsLongUnitBounded P (longRosserWeight upper cut) := by
  intro T hT
  simp only [longRosserWeight, longPrefixWeight]
  split_ifs
  · simp
  · simp

private theorem longPrefixWeight_nonneg_of_even {rho : Finset ℕ → Bool}
    {T : Finset ℕ} (hT : Even T.card) :
    0 ≤ longPrefixWeight rho T := by
  simp only [longPrefixWeight]
  split_ifs
  · rw [Even.neg_one_pow hT]
    norm_num
  · simp

private theorem longPrefixWeight_nonpos_of_odd {rho : Finset ℕ → Bool}
    {T : Finset ℕ} (hT : Odd T.card) :
    longPrefixWeight rho T ≤ 0 := by
  simp only [longPrefixWeight]
  split_ifs
  · rw [Odd.neg_one_pow hT]
    simp
  · simp

private theorem longRosserRho_false_parity {upper : Bool}
    {cut : Finset ℕ → Bool} {T : Finset ℕ}
    (hfalse : longRosserRho upper cut T = false) :
    T.card % 2 = if upper then 1 else 0 := by
  have h : cut T = true ∧
      T.card % 2 = if upper then 1 else 0 := by
    simpa [longRosserRho, longAlternatingParity] using hfalse
  exact h.2

/-- Exact public characterization of a rejected Rosser prefix. -/
theorem longRosserRho_eq_false_iff {upper : Bool}
    {cut : Finset ℕ → Bool} {T : Finset ℕ} :
    longRosserRho upper cut T = false ↔
      cut T = true ∧ T.card % 2 = if upper then 1 else 0 := by
  simp [longRosserRho, longAlternatingParity]

private theorem sum_longRosserWeight_upper_nonneg
    (cut : Finset ℕ → Bool) (B : Finset ℕ) :
    0 ≤ ∑ T ∈ B.powerset, longRosserWeight true cut T := by
  induction B using Finset.induction_on_min with
  | empty => simp [longRosserWeight]
  | insert b U hmin ih =>
      have hb : b ∉ U := by
        intro hb
        have := hmin b hb
        omega
      change 0 ≤ ∑ T ∈ (insert b U).powerset,
        longPrefixWeight (longRosserRho true cut) T
      rw [sum_longPrefixWeight_insert_min (longRosserRho true cut) hb
          (fun u hu ↦ (hmin u hu).le)]
      apply Finset.sum_nonneg
      intro T hT
      by_cases hrho : longRosserRho true cut (insert b T)
      · simp [hrho]
      · simp only [hrho]
        apply longPrefixWeight_nonneg_of_even
        have hpar := longRosserRho_false_parity (upper := true)
          (cut := cut) (T := insert b T) (Bool.eq_false_of_not_eq_true hrho)
        have hbT : b ∉ T := Finset.notMem_of_mem_powerset_of_notMem hT hb
        rw [Finset.card_insert_of_notMem hbT] at hpar
        rw [Nat.even_iff]
        exact Nat.succ_mod_two_eq_one_iff.mp
          (by simpa [Nat.succ_eq_add_one] using hpar)

private theorem sum_longRosserWeight_lower_nonpos
    (cut : Finset ℕ → Bool) {B : Finset ℕ} (hB : B.Nonempty) :
    ∑ T ∈ B.powerset, longRosserWeight false cut T ≤ 0 := by
  induction B using Finset.induction_on_min with
  | empty => simp at hB
  | insert b U hmin ih =>
      have hb : b ∉ U := by
        intro hb
        have := hmin b hb
        omega
      change (∑ T ∈ (insert b U).powerset,
        longPrefixWeight (longRosserRho false cut) T) ≤ 0
      rw [sum_longPrefixWeight_insert_min (longRosserRho false cut) hb
          (fun u hu ↦ (hmin u hu).le)]
      apply Finset.sum_nonpos
      intro T hT
      by_cases hrho : longRosserRho false cut (insert b T)
      · simp [hrho]
      · simp only [hrho]
        apply longPrefixWeight_nonpos_of_odd
        have hpar := longRosserRho_false_parity (upper := false)
          (cut := cut) (T := insert b T) (Bool.eq_false_of_not_eq_true hrho)
        have hbT : b ∉ T := Finset.notMem_of_mem_powerset_of_notMem hT hb
        rw [Finset.card_insert_of_notMem hbT] at hpar
        rw [← Nat.not_even_iff_odd, Nat.even_iff]
        exact ne_of_eq_of_ne
          (Nat.succ_mod_two_eq_zero_iff.mp
            (by simpa [Nat.succ_eq_add_one] using hpar))
          (by norm_num)

/-- The parity-prefix construction gives genuine lower and upper combinatorial
sieve weights for every cutoff predicate. -/
theorem longRosserWeight_sieves (P : Finset ℕ) (cut : Finset ℕ → Bool) :
    IsLongLowerSieveWeight P (longRosserWeight false cut) ∧
      IsLongUpperSieveWeight P (longRosserWeight true cut) := by
  constructor
  · intro B hBP
    by_cases hB : B = ∅
    · subst B
      simp [longRosserWeight]
    · simp only [hB, ↓reduceIte]
      exact sum_longRosserWeight_lower_nonpos cut
        (Finset.nonempty_iff_ne_empty.mpr hB)
  · intro B hBP
    by_cases hB : B = ∅
    · subst B
      simp [longRosserWeight]
    · simp only [hB, ↓reduceIte]
      exact sum_longRosserWeight_upper_nonneg cut B

/-! ### The concrete beta cutoff and level support -/

/-- The integral beta-sieve cutoff.  A prefix is cut when its squarefree
product, multiplied by a beta power of its smallest (hence last) prime, reaches
the distribution level `D`.  Removing the minimum of a set corresponds to
removing the last prime from its decreasing enumeration. -/
def longBetaRosserCut (D beta : ℕ) (T : Finset ℕ) : Bool :=
  if hT : T.Nonempty then
    decide (D ≤ longSieveModulus T * (T.min' hT) ^ beta)
  else false

@[simp]
theorem longBetaRosserCut_empty (D beta : ℕ) :
    longBetaRosserCut D beta ∅ = false := by
  simp [longBetaRosserCut]

private theorem longPrefixAllowed_head {rho : Finset ℕ → Bool}
    {T : Finset ℕ} (hT : T.Nonempty)
    (hallow : longPrefixAllowed rho T = true) : rho T = true := by
  rw [longPrefixAllowed, dif_pos hT] at hallow
  exact (Bool.and_eq_true_iff.mp hallow).1

private theorem longPrefixAllowed_tail {rho : Finset ℕ → Bool}
    {T : Finset ℕ} (hT : T.Nonempty)
    (hallow : longPrefixAllowed rho T = true) :
    longPrefixAllowed rho (T.erase (T.min' hT)) = true := by
  rw [longPrefixAllowed, dif_pos hT] at hallow
  exact (Bool.and_eq_true_iff.mp hallow).2

/-- A nonzero Rosser weight certifies that every decreasing prefix passed its
continuation rule. -/
theorem longRosserWeight_ne_zero_prefixAllowed
    {upper : Bool} {cut : Finset ℕ → Bool} {T : Finset ℕ}
    (hw : longRosserWeight upper cut T ≠ 0) :
    longPrefixAllowed (longRosserRho upper cut) T = true := by
  cases hallow : longPrefixAllowed (longRosserRho upper cut) T <;>
    simp [longRosserWeight, longPrefixWeight, hallow] at hw ⊢

private theorem longRosserRho_true_of_target_imp_cut_false
    {upper : Bool} {cut : Finset ℕ → Bool} {T : Finset ℕ}
    (hrho : longRosserRho upper cut T = true)
    (hpar : T.card % 2 = if upper then 1 else 0) :
    cut T = false := by
  cases hcut : cut T <;>
    simp [longRosserRho, longAlternatingParity, hcut, hpar] at hrho ⊢

private theorem longBetaRosserCut_eq_false_iff {D beta : ℕ}
    {T : Finset ℕ} (hT : T.Nonempty) :
    longBetaRosserCut D beta T = false ↔
      longSieveModulus T * (T.min' hT) ^ beta < D := by
  simp [longBetaRosserCut, hT]

/-- Exact public rejection criterion for the integral beta-Rosser rule. -/
theorem longBetaRosserRho_eq_false_iff {D beta : ℕ} {upper : Bool}
    {T : Finset ℕ} (hT : T.Nonempty) :
    longRosserRho upper (longBetaRosserCut D beta) T = false ↔
      D ≤ longSieveModulus T * (T.min' hT) ^ beta ∧
        T.card % 2 = if upper then 1 else 0 := by
  rw [longRosserRho_eq_false_iff]
  simp [longBetaRosserCut, hT]

private theorem longSieveModulus_erase_min {T : Finset ℕ}
    (hT : T.Nonempty) :
    longSieveModulus T =
      T.min' hT * longSieveModulus (T.erase (T.min' hT)) := by
  simp only [longSieveModulus]
  exact (Finset.mul_prod_erase T id (T.min'_mem hT)).symm

/-- The concrete Rosser weights are supported strictly below `D`.  The only
endpoint hypotheses needed are `1 < D`, every sieving prime is below `D`, and
the integral beta parameter is positive. -/
theorem longBetaRosserWeight_levelSupported
    {D beta : ℕ} {P : Finset ℕ}
    (hD : 1 < D) (hbeta : 1 ≤ beta)
    (hprime : ∀ p ∈ P, p.Prime) (hsmall : ∀ p ∈ P, p < D)
    (upper : Bool) :
    IsLongLevelSupported D P
      (longRosserWeight upper (longBetaRosserCut D beta)) := by
  intro T hTPower hDT
  have hTP : T ⊆ P := Finset.mem_powerset.mp hTPower
  by_contra hw
  have hallow := longRosserWeight_ne_zero_prefixAllowed hw
  have hlt : longSieveModulus T < D := by
    by_cases hT0 : T = ∅
    · subst T
      simpa [longSieveModulus] using hD
    have hT : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT0
    by_cases hpar : T.card % 2 = if upper then 1 else 0
    · have hrho := longPrefixAllowed_head hT hallow
      have hcut : longBetaRosserCut D beta T = false :=
        longRosserRho_true_of_target_imp_cut_false hrho hpar
      have hcutlt :=
        (longBetaRosserCut_eq_false_iff hT).mp hcut
      have hmprime : (T.min' hT).Prime :=
        hprime _ (hTP (T.min'_mem hT))
      have hpow : 1 ≤ (T.min' hT) ^ beta := by
        exact one_le_pow₀ hmprime.one_le
      exact (le_mul_of_one_le_right (Nat.zero_le _) hpow).trans_lt hcutlt
    · by_cases hcard : T.card = 1
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
        simpa [longSieveModulus] using hsmall p (hTP (by simp))
      · let m := T.min' hT
        let U := T.erase m
        have hmT : m ∈ T := by
          simpa [m] using T.min'_mem hT
        have hcardU : U.card = T.card - 1 := by
          simpa [U, m] using Finset.card_erase_of_mem hmT
        have hcardT : 2 ≤ T.card := by
          have : 0 < T.card := Finset.card_pos.mpr hT
          omega
        have hU : U.Nonempty := by
          exact Finset.card_pos.mp (by omega)
        have hallowU :
            longPrefixAllowed
              (longRosserRho upper (longBetaRosserCut D beta)) U = true := by
          simpa [U, m] using longPrefixAllowed_tail hT hallow
        have hparU : U.card % 2 = if upper then 1 else 0 := by
          have hmodT : T.card % 2 < 2 := Nat.mod_lt _ (by omega)
          have hmodU : U.card % 2 < 2 := Nat.mod_lt _ (by omega)
          cases upper <;> simp_all <;> omega
        have hrhoU := longPrefixAllowed_head hU hallowU
        have hcutU : longBetaRosserCut D beta U = false :=
          longRosserRho_true_of_target_imp_cut_false hrhoU hparU
        have hcutUlt :=
          (longBetaRosserCut_eq_false_iff hU).mp hcutU
        have hmUprime : (U.min' hU).Prime := by
          apply hprime _
          exact hTP (Finset.mem_of_mem_erase (U.min'_mem hU))
        have hm_lt : m < U.min' hU := by
          simpa [U, m] using
            Finset.min'_lt_of_mem_erase_min' T hT (U.min'_mem hU)
        have hm_pow : m ≤ (U.min' hU) ^ beta := by
          calc
            m ≤ U.min' hU := hm_lt.le
            _ = (U.min' hU) ^ 1 := by simp
            _ ≤ (U.min' hU) ^ beta :=
              pow_le_pow_right' hmUprime.one_le hbeta
        have hmodulus :
            longSieveModulus T ≤
              longSieveModulus U * (U.min' hU) ^ beta := by
          rw [longSieveModulus_erase_min hT]
          simpa [U, m, Nat.mul_comm] using
            Nat.mul_le_mul_right (longSieveModulus U) hm_pow
        exact hmodulus.trans_lt hcutUlt
  omega

private theorem longPrefixAllowed_of_cut_false
    (upper : Bool) (cut : Finset ℕ → Bool) (T : Finset ℕ)
    (hcut : ∀ U, U ⊆ T → cut U = false) :
    longPrefixAllowed (longRosserRho upper cut) T = true := by
  induction T using Finset.strongInductionOn
  rename_i T ih
  by_cases hT : T.Nonempty
  · rw [longPrefixAllowed, dif_pos hT]
    have htail : T.erase (T.min' hT) ⊂ T :=
      Finset.erase_ssubset (T.min'_mem hT)
    have ihTail := ih _ htail
      (fun U hU ↦ hcut U (hU.trans htail.subset))
    simp [longRosserRho, hcut T (by rfl), ihTail]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

private theorem longSieveModulus_le_pow_card {z : ℕ} {T : Finset ℕ}
    (hTz : ∀ p ∈ T, p ≤ z) :
    longSieveModulus T ≤ z ^ T.card := by
  simp only [longSieveModulus]
  exact Finset.prod_le_pow_card T id z hTz

/-- Below cardinality `K`, the beta weights agree with full
inclusion--exclusion whenever `z^(K+beta)` is still below the distribution
level.  This is the first finite input in the ensuing density-tail estimate. -/
theorem longBetaRosserWeight_eq_exact_of_card_lt
    {D beta z K : ℕ} {P T : Finset ℕ}
    (hz : 1 ≤ z) (hPz : ∀ p ∈ P, p ≤ z)
    (hlevel : z ^ (K + beta) < D)
    (hTP : T ⊆ P) (hcard : T.card < K) (upper : Bool) :
    longRosserWeight upper (longBetaRosserCut D beta) T =
      (-1 : ℚ) ^ T.card := by
  have hcut : ∀ U, U ⊆ T → longBetaRosserCut D beta U = false := by
    intro U hUT
    by_cases hU : U.Nonempty
    · rw [longBetaRosserCut_eq_false_iff hU]
      have hUz : ∀ p ∈ U, p ≤ z := fun p hp ↦ hPz p (hTP (hUT hp))
      have hmod := longSieveModulus_le_pow_card hUz
      have hminz : U.min' hU ≤ z := hUz _ (U.min'_mem hU)
      have hpowmin : (U.min' hU) ^ beta ≤ z ^ beta :=
        Nat.pow_le_pow_left hminz beta
      have hprod :
          longSieveModulus U * (U.min' hU) ^ beta ≤
            z ^ U.card * z ^ beta :=
        Nat.mul_le_mul hmod hpowmin
      have hexp : U.card + beta ≤ K + beta := by
        have := Finset.card_le_card hUT
        omega
      calc
        longSieveModulus U * (U.min' hU) ^ beta ≤
            z ^ U.card * z ^ beta := hprod
        _ = z ^ (U.card + beta) := (pow_add z U.card beta).symm
        _ ≤ z ^ (K + beta) := pow_le_pow_right' hz hexp
        _ < D := hlevel
    · simp [Finset.not_nonempty_iff_eq_empty.mp hU]
  have hallow := longPrefixAllowed_of_cut_false upper
    (longBetaRosserCut D beta) T hcut
  simp [longRosserWeight, longPrefixWeight, hallow]

/-- Every decreasing prefix satisfies the weak beta inequality
`q_{j-1} p_j^beta < D`.  This is the form that iterates cleanly after taking
logarithms. -/
def longAllBetaPrefixes (D beta : ℕ) (T : Finset ℕ) : Prop :=
  if hT : T.Nonempty then
    longSieveModulus (T.erase (T.min' hT)) * (T.min' hT) ^ beta < D ∧
      longAllBetaPrefixes D beta (T.erase (T.min' hT))
  else True
termination_by T.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (T.min'_mem hT)

@[simp]
theorem longAllBetaPrefixes_empty (D beta : ℕ) :
    longAllBetaPrefixes D beta ∅ := by
  rw [longAllBetaPrefixes]
  simp

theorem longAllBetaPrefixes_head {D beta : ℕ} {T : Finset ℕ}
    (hT : T.Nonempty) (hprefix : longAllBetaPrefixes D beta T) :
    longSieveModulus (T.erase (T.min' hT)) *
        (T.min' hT) ^ beta < D := by
  rw [longAllBetaPrefixes, dif_pos hT] at hprefix
  exact hprefix.1

theorem longAllBetaPrefixes_tail {D beta : ℕ} {T : Finset ℕ}
    (hT : T.Nonempty) (hprefix : longAllBetaPrefixes D beta T) :
    longAllBetaPrefixes D beta (T.erase (T.min' hT)) := by
  rw [longAllBetaPrefixes, dif_pos hT] at hprefix
  exact hprefix.2

/-- Iterating the weak beta inequalities leaves a fixed fraction
`((beta-1)/beta)^r` of the initial logarithmic level after `r` primes. -/
theorem longAllBetaPrefixes_log_remainder
    {D beta : ℕ} {T : Finset ℕ}
    (hD : 1 < D) (hbeta : 2 ≤ beta)
    (hprime : ∀ p ∈ T, p.Prime)
    (hprefix : longAllBetaPrefixes D beta T) :
    (((beta - 1 : ℕ) : ℝ) / beta) ^ T.card * Real.log D ≤
      Real.log D - Real.log (longSieveModulus T) := by
  induction T using Finset.strongInductionOn
  rename_i T ih
  by_cases hT : T.Nonempty
  · let m := T.min' hT
    let U := T.erase m
    have hmT : m ∈ T := by simpa [m] using T.min'_mem hT
    have hmprime : m.Prime := hprime m hmT
    have hUsub : U ⊂ T := by
      simpa [U, m] using Finset.erase_ssubset (T.min'_mem hT)
    have hprimeU : ∀ p ∈ U, p.Prime := by
      intro p hp
      exact hprime p (Finset.mem_of_mem_erase hp)
    have hprefixU : longAllBetaPrefixes D beta U := by
      simpa [U, m] using longAllBetaPrefixes_tail hT hprefix
    have ihU := ih U hUsub hprimeU hprefixU
    have hhead := longAllBetaPrefixes_head hT hprefix
    have hhead' : longSieveModulus U * m ^ beta < D := by
      simpa [U, m] using hhead
    have hmodUpos : 0 < longSieveModulus U :=
      longSieveModulus_pos hprimeU
    have hcastHead :
        (longSieveModulus U : ℝ) * (m : ℝ) ^ beta < (D : ℝ) := by
      exact_mod_cast hhead'
    have hmodURne : (longSieveModulus U : ℝ) ≠ 0 := by
      exact_mod_cast hmodUpos.ne'
    have hmRpos : (0 : ℝ) < m := by exact_mod_cast hmprime.pos
    have hmPowRne : (m : ℝ) ^ beta ≠ 0 := pow_ne_zero _ hmRpos.ne'
    have hlogHead :
        Real.log (longSieveModulus U) +
            (beta : ℝ) * Real.log m < Real.log D := by
      calc
        Real.log (longSieveModulus U) +
            (beta : ℝ) * Real.log m =
            Real.log ((longSieveModulus U : ℝ) * (m : ℝ) ^ beta) := by
          rw [Real.log_mul hmodURne hmPowRne, Real.log_pow]
        _ < Real.log D := Real.strictMonoOn_log
          (Set.mem_Ioi.mpr (mul_pos (by exact_mod_cast hmodUpos) (pow_pos hmRpos _)))
          (Set.mem_Ioi.mpr (by exact_mod_cast (Nat.zero_lt_of_lt hD))) hcastHead
    have hbetaR : (0 : ℝ) < beta := by exact_mod_cast (by omega : 0 < beta)
    have hmLogBound :
        Real.log m ≤
          (Real.log D - Real.log (longSieveModulus U)) / beta := by
      rw [le_div_iff₀ hbetaR]
      linarith
    have hratio :
        (((beta - 1 : ℕ) : ℝ) / beta) = 1 - 1 / (beta : ℝ) := by
      have : (1 : ℝ) ≤ beta := by exact_mod_cast (by omega : 1 ≤ beta)
      rw [Nat.cast_sub (by omega : 1 ≤ beta)]
      field_simp
      ring
    have hcard : T.card = U.card + 1 := by
      rw [show T = insert m U by simp [U, m, hmT],
        Finset.card_insert_of_notMem]
      simp [U]
    have hmodEq : longSieveModulus T = m * longSieveModulus U := by
      simpa [m, U] using longSieveModulus_erase_min hT
    rw [hcard, pow_succ, hmodEq]
    have hlogMod : Real.log (m * longSieveModulus U) =
        Real.log m + Real.log (longSieveModulus U) := by
      exact Real.log_mul hmRpos.ne' hmodURne
    rw [show Real.log (↑(m * longSieveModulus U) : ℝ) =
      Real.log m + Real.log (longSieveModulus U) by
        simpa only [Nat.cast_mul] using hlogMod, hratio]
    rw [hratio] at ihU
    have hbetaOneR : (1 : ℝ) ≤ beta := by
      exact_mod_cast (by omega : 1 ≤ beta)
    have hratio0 : 0 ≤ 1 - 1 / (beta : ℝ) := by
      rw [sub_nonneg, div_le_one hbetaR]
      exact hbetaOneR
    have hlogD0 : 0 ≤ Real.log (D : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hD.le)
    have hRnonneg : 0 ≤ Real.log D - Real.log (longSieveModulus U) := by
      exact (mul_nonneg (pow_nonneg hratio0 _) hlogD0).trans ihU
    calc
      (1 - 1 / (beta : ℝ)) ^ U.card * (1 - 1 / (beta : ℝ)) *
          Real.log D =
          (1 - 1 / (beta : ℝ)) *
            ((1 - 1 / (beta : ℝ)) ^ U.card * Real.log D) := by ring
      _ ≤ (1 - 1 / (beta : ℝ)) *
          (Real.log D - Real.log (longSieveModulus U)) := by
        apply mul_le_mul_of_nonneg_left ihU
        exact hratio0
      _ = (Real.log D - Real.log (longSieveModulus U)) -
          (Real.log D - Real.log (longSieveModulus U)) / beta := by ring
      _ ≤ (Real.log D - Real.log (longSieveModulus U)) - Real.log m := by
        linarith
      _ = Real.log D -
          (Real.log m + Real.log (longSieveModulus U)) := by ring
  · have hTempty := Finset.not_nonempty_iff_eq_empty.mp hT
    subst T
    simp [longSieveModulus]

private theorem longPrefixAllowed_beta_to_allPrefixes
    {D beta : ℕ} (upper : Bool) {T : Finset ℕ}
    (hprime : ∀ p ∈ T, p.Prime)
    (hpow : ∀ p ∈ T, p ^ beta < D)
    (hallow : longPrefixAllowed
      (longRosserRho upper (longBetaRosserCut D beta)) T = true) :
    longAllBetaPrefixes D beta T := by
  induction T using Finset.strongInductionOn
  rename_i T ih
  by_cases hT : T.Nonempty
  · let m := T.min' hT
    let U := T.erase m
    have hmT : m ∈ T := by simpa [m] using T.min'_mem hT
    have hUsub : U ⊂ T := by
      simpa [U, m] using Finset.erase_ssubset (T.min'_mem hT)
    have hallowU : longPrefixAllowed
        (longRosserRho upper (longBetaRosserCut D beta)) U = true := by
      simpa [U, m] using longPrefixAllowed_tail hT hallow
    have ihU : longAllBetaPrefixes D beta U :=
      ih U hUsub
        (fun p hp ↦ hprime p (Finset.mem_of_mem_erase hp))
        (fun p hp ↦ hpow p (Finset.mem_of_mem_erase hp)) hallowU
    rw [longAllBetaPrefixes, dif_pos hT]
    refine ⟨?_, by simpa [U, m] using ihU⟩
    have hrhoT := longPrefixAllowed_head hT hallow
    by_cases hpar : T.card % 2 = if upper then 1 else 0
    · have hcutT : longBetaRosserCut D beta T = false :=
        longRosserRho_true_of_target_imp_cut_false hrhoT hpar
      have hstrong := (longBetaRosserCut_eq_false_iff hT).mp hcutT
      have hmone : 1 ≤ m :=
        (hprime m hmT).one_le
      have hweak : longSieveModulus U * m ^ beta ≤
          longSieveModulus T * m ^ beta := by
        apply Nat.mul_le_mul_right
        rw [longSieveModulus_erase_min hT]
        simpa [U, m, Nat.mul_comm] using
          Nat.le_mul_of_pos_left (longSieveModulus U) (by omega : 0 < m)
      exact hweak.trans_lt hstrong
    · by_cases hU : U.Nonempty
      · have hrhoU := longPrefixAllowed_head hU hallowU
        have hcardTU : U.card + 1 = T.card := by
          simpa [U, m] using Finset.card_erase_add_one hmT
        have hparU : U.card % 2 = if upper then 1 else 0 := by
          have hmodT : T.card % 2 < 2 := Nat.mod_lt _ (by omega)
          have hmodU : U.card % 2 < 2 := Nat.mod_lt _ (by omega)
          cases upper <;> simp_all <;> omega
        have hcutU : longBetaRosserCut D beta U = false :=
          longRosserRho_true_of_target_imp_cut_false hrhoU hparU
        have hstrongU := (longBetaRosserCut_eq_false_iff hU).mp hcutU
        have hmle : m ≤ U.min' hU := by
          exact (Finset.min'_lt_of_mem_erase_min' T hT
            (by simpa [U, m] using U.min'_mem hU)).le
        have hpowle : m ^ beta ≤ (U.min' hU) ^ beta :=
          Nat.pow_le_pow_left hmle beta
        exact (Nat.mul_le_mul_left (longSieveModulus U) hpowle).trans_lt
          hstrongU
      · have hUempty := Finset.not_nonempty_iff_eq_empty.mp hU
        simpa [U, m, hUempty, longSieveModulus] using hpow m hmT
  · have hTempty := Finset.not_nonempty_iff_eq_empty.mp hT
    subst T
    exact longAllBetaPrefixes_empty D beta

private theorem longRosserRho_false_cut_true {upper : Bool}
    {cut : Finset ℕ → Bool} {T : Finset ℕ}
    (hfalse : longRosserRho upper cut T = false) : cut T = true := by
  have h : cut T = true ∧
      T.card % 2 = if upper then 1 else 0 := by
    simpa [longRosserRho, longAlternatingParity] using hfalse
  exact h.1

/-- A first stopped beta prefix has a quantitatively large least prime.  This
is the finite logarithmic core of the crude fundamental-lemma proof. -/
theorem longBetaFirstStop_min_log_level
    {D beta : ℕ} (upper : Bool) {T : Finset ℕ}
    (hD : 1 < D) (hbeta : 2 ≤ beta)
    (hT : T.Nonempty) (hprime : ∀ p ∈ T, p.Prime)
    (hpow : ∀ p ∈ T, p ^ beta < D)
    (hstop : longRosserRho upper (longBetaRosserCut D beta) T = false)
    (hpred : longPrefixAllowed
      (longRosserRho upper (longBetaRosserCut D beta))
        (T.erase (T.min' hT)) = true) :
    (((beta - 1 : ℕ) : ℝ) / beta) ^ (T.card - 1) * Real.log D ≤
      (beta + 1 : ℕ) * Real.log (T.min' hT) := by
  let m := T.min' hT
  let U := T.erase m
  have hmT : m ∈ T := by simpa [m] using T.min'_mem hT
  have hUsub : U ⊆ T := Finset.erase_subset _ _
  have hprimeU : ∀ p ∈ U, p.Prime :=
    fun p hp ↦ hprime p (hUsub hp)
  have hpowU : ∀ p ∈ U, p ^ beta < D :=
    fun p hp ↦ hpow p (hUsub hp)
  have hpredU : longPrefixAllowed
      (longRosserRho upper (longBetaRosserCut D beta)) U = true := by
    simpa [U, m] using hpred
  have hallU : longAllBetaPrefixes D beta U :=
    longPrefixAllowed_beta_to_allPrefixes upper hprimeU hpowU hpredU
  have hremain := longAllBetaPrefixes_log_remainder hD hbeta hprimeU hallU
  have hcardU : U.card = T.card - 1 := by
    simpa [U, m] using Finset.card_erase_of_mem hmT
  rw [hcardU] at hremain
  have hcut : longBetaRosserCut D beta T = true :=
    longRosserRho_false_cut_true hstop
  have hstopNat : D ≤ longSieveModulus T * m ^ beta := by
    simpa [longBetaRosserCut, hT, m] using hcut
  have hmodEq : longSieveModulus T = m * longSieveModulus U := by
    simpa [m, U] using longSieveModulus_erase_min hT
  have hmprime := hprime m hmT
  have hmodUpos := longSieveModulus_pos hprimeU
  have hstopR : (D : ℝ) ≤
      (longSieveModulus U : ℝ) * (m : ℝ) ^ (beta + 1) := by
    rw [hmodEq] at hstopNat
    exact_mod_cast (by
      simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm,
        Nat.mul_comm] using hstopNat)
  have hmRpos : (0 : ℝ) < m := by exact_mod_cast hmprime.pos
  have hmodURpos : (0 : ℝ) < longSieveModulus U := by
    exact_mod_cast hmodUpos
  have hlogStop : Real.log D ≤
      Real.log (longSieveModulus U) +
        ((beta + 1 : ℕ) : ℝ) * Real.log m := by
    calc
      Real.log D ≤ Real.log
          ((longSieveModulus U : ℝ) * (m : ℝ) ^ (beta + 1)) :=
        Real.strictMonoOn_log.monotoneOn
          (Set.mem_Ioi.mpr (by exact_mod_cast (Nat.zero_lt_of_lt hD)))
          (Set.mem_Ioi.mpr (mul_pos hmodURpos (pow_pos hmRpos _))) hstopR
      _ = Real.log (longSieveModulus U) +
          ((beta + 1 : ℕ) : ℝ) * Real.log m := by
        rw [Real.log_mul hmodURpos.ne' (pow_ne_zero _ hmRpos.ne'),
          Real.log_pow]
  exact hremain.trans (by linarith)

/-- If the level has logarithmic size at least `beta * log z`, every first
stopped prefix of length `r` has least prime at least the logarithmic scale
`((beta-1)/beta)^r log z`. -/
theorem longBetaFirstStop_min_log_siftingLevel
    {D beta z : ℕ} (upper : Bool) {T : Finset ℕ}
    (hD : 1 < D) (hbeta : 2 ≤ beta) (hz : 1 < z)
    (hlevel : (beta : ℝ) * Real.log z ≤ Real.log D)
    (hT : T.Nonempty) (hprime : ∀ p ∈ T, p.Prime)
    (hpow : ∀ p ∈ T, p ^ beta < D)
    (hstop : longRosserRho upper (longBetaRosserCut D beta) T = false)
    (hpred : longPrefixAllowed
      (longRosserRho upper (longBetaRosserCut D beta))
        (T.erase (T.min' hT)) = true) :
    (((beta - 1 : ℕ) : ℝ) / beta) ^ T.card * Real.log z ≤
      Real.log (T.min' hT) := by
  have hcore := longBetaFirstStop_min_log_level upper hD hbeta hT
    hprime hpow hstop hpred
  let a : ℝ := (((beta - 1 : ℕ) : ℝ) / beta)
  have ha0 : 0 ≤ a := by positivity
  have hcard : T.card = (T.card - 1) + 1 := by
    have := Finset.card_pos.mpr hT
    omega
  have hbetaR : (0 : ℝ) < beta := by exact_mod_cast (by omega : 0 < beta)
  have hcoef : a * (beta + 1 : ℕ) ≤ (beta : ℝ) := by
    dsimp [a]
    rw [Nat.cast_sub (by omega : 1 ≤ beta)]
    push_cast
    rw [div_eq_mul_inv]
    calc
      ((beta : ℝ) - 1) * (beta : ℝ)⁻¹ * ((beta : ℝ) + 1) =
          (((beta : ℝ) - 1) * ((beta : ℝ) + 1)) / beta := by
        rw [div_eq_mul_inv]
        ring
      _ ≤ (beta : ℝ) := by
        rw [div_le_iff₀ hbetaR]
        nlinarith
  rw [hcard, pow_succ]
  have hscaledLevel : a ^ (T.card - 1) *
      ((beta : ℝ) * Real.log z) ≤
      a ^ (T.card - 1) * Real.log D :=
    mul_le_mul_of_nonneg_left hlevel (pow_nonneg ha0 _)
  calc
    a ^ (T.card - 1) * a * Real.log z =
        a ^ (T.card - 1) * (a * Real.log z) := by ring
    _ ≤ a ^ (T.card - 1) *
        (((beta : ℝ) / (beta + 1 : ℕ)) * Real.log z) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha0 _)
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hz.le))
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (beta + 1 : ℕ))]
      exact hcoef
    _ = (a ^ (T.card - 1) * ((beta : ℝ) * Real.log z)) /
        (beta + 1 : ℕ) := by ring
    _ ≤ (a ^ (T.card - 1) * Real.log D) /
        (beta + 1 : ℕ) := by
      gcongr
    _ ≤ Real.log (T.min' hT) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (beta + 1 : ℕ))]
      simpa [a, mul_comm] using hcore

/-- For a system supported on the exact prime interval `[2,z)`, every first
stopped prefix satisfies the clean exponential lower bound for its least
prime. -/
theorem longBetaFirstStop_min_log_primesBelow
    {D beta z : ℕ} (upper : Bool) {T : Finset ℕ}
    (hD : 1 < D) (hbeta : 2 ≤ beta) (hz : 2 ≤ z)
    (hlevel : (beta : ℝ) * Real.log z ≤ Real.log D)
    (hT : T.Nonempty)
    (hTz : T ⊆ dimensionPrimeRange 2 z)
    (hstop : longRosserRho upper (longBetaRosserCut D beta) T = false)
    (hpred : longPrefixAllowed
      (longRosserRho upper (longBetaRosserCut D beta))
        (T.erase (T.min' hT)) = true) :
    (((beta - 1 : ℕ) : ℝ) / beta) ^ T.card * Real.log z ≤
      Real.log (T.min' hT) := by
  apply longBetaFirstStop_min_log_siftingLevel upper hD hbeta
    (by omega) hlevel hT
  · intro p hp
    exact (mem_dimensionPrimeRange.mp (hTz hp)).1
  · intro p hp
    have hpz := (mem_dimensionPrimeRange.mp (hTz hp)).2.2
    have hple : p ≤ z := hpz.le
    have hpow : p ^ beta ≤ z ^ beta := Nat.pow_le_pow_left hple beta
    have hzRpos : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
    have hDlog : Real.log (z ^ beta : ℕ) ≤ Real.log D := by
      rw [Nat.cast_pow, Real.log_pow]
      simpa [mul_comm] using hlevel
    have hpowD : z ^ beta ≤ D := by
      have hzpowRpos : (0 : ℝ) < (z ^ beta : ℕ) := by positivity
      have hDRpos : (0 : ℝ) < D := by exact_mod_cast (Nat.zero_lt_of_lt hD)
      exact_mod_cast (Real.log_le_log_iff hzpowRpos hDRpos).mp hDlog
    have hle : p ^ beta ≤ D := hpow.trans hpowD
    by_contra hnot
    have heq : p ^ beta = D := Nat.le_antisymm hle (by omega)
    have hzEqD : z ^ beta = D := Nat.le_antisymm hpowD (by omega)
    have hpEqZ : p = z := by
      have hpowEq : p ^ beta = z ^ beta := by omega
      have hmono : StrictMono (fun n : ℕ ↦ n ^ beta) :=
        strictMono_nat_of_lt_succ fun n ↦ by
          apply Nat.pow_lt_pow_left
          · exact Nat.lt_succ_self n
          · omega
      exact hmono.injective hpowEq
    omega
  · exact hstop
  · exact hpred

/-! ### Exact stopped-prefix density decomposition -/

/-- The real local sum of a Rosser weight against arbitrary local factors.
This abstraction isolates the combinatorial fundamental-lemma calculation
from the later specialization `g(p)=ν(p)/p`. -/
noncomputable def longRosserWeightedDensityR (upper : Bool)
    (cut : Finset ℕ → Bool) (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  ∑ T ∈ P.powerset,
    (longRosserWeight upper cut T : ℝ) * ∏ p ∈ T, g p

/-- If `p` is a maximal member of a finite set, passing every decreasing
prefix forces the terminal singleton `{p}` to pass as well. -/
theorem longPrefixAllowed_singleton_of_mem_of_max
    (rho : Finset ℕ → Bool) {T : Finset ℕ} {p : ℕ}
    (hp : p ∈ T) (hmax : ∀ q ∈ T, q ≤ p)
    (hallow : longPrefixAllowed rho T = true) :
    longPrefixAllowed rho {p} = true := by
  induction T using Finset.strongInductionOn
  rename_i T ih
  by_cases hTp : T = {p}
  · simpa [hTp] using hallow
  · have hT : T.Nonempty := ⟨p, hp⟩
    let m := T.min' hT
    let U := T.erase m
    have hmT : m ∈ T := by simpa [m] using T.min'_mem hT
    have hmp : m ≤ p := Finset.min'_le T p hp
    have hmpne : m ≠ p := by
      intro heq
      apply hTp
      ext q
      simp only [Finset.mem_singleton]
      constructor
      · intro hq
        have hpq := hmax q hq
        have hmq := Finset.min'_le T q hq
        omega
      · rintro rfl
        exact hp
    have hpU : p ∈ U := by
      exact Finset.mem_erase.mpr ⟨hmpne.symm, hp⟩
    have hUT : U ⊂ T := by
      exact Finset.erase_ssubset hmT
    have hallowU : longPrefixAllowed rho U = true := by
      rw [longPrefixAllowed, dif_pos hT] at hallow
      exact (Bool.and_eq_true_iff.mp hallow).2
    exact ih U hUT hpU (fun q hq ↦ hmax q (Finset.mem_of_mem_erase hq)) hallowU

/-- For the classical upper beta-two Rosser rule, any divisor containing a
prime `p` with `D ≤ p³` has zero weight.  This is the precise terminal-edge
cutoff used in the sharp linear-sieve specialization. -/
theorem longBetaRosserWeight_upper_eq_zero_of_cube_ge
    {D : ℕ} {T : Finset ℕ} {p : ℕ}
    (hpT : p ∈ T) (hpD : D ≤ p ^ 3) :
    longRosserWeight true (longBetaRosserCut D 2) T = 0 := by
  let q := T.max' ⟨p, hpT⟩
  have hqT : q ∈ T := by simpa [q] using T.max'_mem ⟨p, hpT⟩
  have hpq : p ≤ q := Finset.le_max' T p hpT
  have hqD : D ≤ q ^ 3 := hpD.trans (Nat.pow_le_pow_left hpq 3)
  have hqstop :
      longRosserRho true (longBetaRosserCut D 2) {q} = false := by
    rw [longBetaRosserRho_eq_false_iff (Finset.singleton_nonempty q)]
    simp only [longSieveModulus, Finset.prod_singleton, Finset.min'_singleton,
      Finset.card_singleton, Nat.one_mod, if_pos, and_true]
    simpa [pow_succ, mul_assoc] using hqD
  by_cases hallow :
      longPrefixAllowed (longRosserRho true (longBetaRosserCut D 2)) T = true
  · have hsingleton := longPrefixAllowed_singleton_of_mem_of_max
      (longRosserRho true (longBetaRosserCut D 2)) hqT
      (fun r hr ↦ Finset.le_max' T r hr) hallow
    rw [longPrefixAllowed, dif_pos (Finset.singleton_nonempty q)] at hsingleton
    simp [hqstop] at hsingleton
  · by_contra hweight
    exact hallow (longRosserWeight_ne_zero_prefixAllowed hweight)

/-- The upper beta-two weighted density is unchanged after deleting all
ambient primes with `D ≤ p³`; every omitted term has zero Rosser weight. -/
theorem longRosserWeightedDensityR_upper_beta_two_filter_cube
    (D : ℕ) (g : ℕ → ℝ) (P : Finset ℕ) :
    longRosserWeightedDensityR true (longBetaRosserCut D 2) g P =
      longRosserWeightedDensityR true (longBetaRosserCut D 2) g
        (P.filter fun p ↦ p ^ 3 < D) := by
  unfold longRosserWeightedDensityR
  symm
  apply Finset.sum_subset
  · exact Finset.powerset_mono.mpr (Finset.filter_subset _ _)
  · intro T hTP hTfilter
    have hTsubP : T ⊆ P := Finset.mem_powerset.mp hTP
    have hnsub : ¬ T ⊆ P.filter fun p ↦ p ^ 3 < D := by
      simpa [Finset.mem_powerset] using hTfilter
    obtain ⟨p, hpT, hpnot⟩ := Finset.not_subset.mp hnsub
    have hpP : p ∈ P := hTsubP hpT
    have hpD : D ≤ p ^ 3 := by
      simpa [hpP] using hpnot
    rw [longBetaRosserWeight_upper_eq_zero_of_cube_ge hpT hpD]
    simp

/-- The unsigned mass created at a newly stopped prefix. -/
noncomputable def longRosserNewStopMassR (upper : Bool)
    (cut : Finset ℕ → Bool) (g : ℕ → ℝ) (b : ℕ)
    (U : Finset ℕ) : ℝ :=
  g b * ∑ T ∈ U.powerset,
    if longRosserRho upper cut (insert b T) = false then
      |(longRosserWeight upper cut T : ℝ)| * ∏ p ∈ T, g p
    else 0

/-- Recursive first-stopped-prefix mass.  At each minimum prime, previously
stopped prefixes acquire the complementary factor `1-g(p)`, while prefixes
stopped for the first time contribute `longRosserNewStopMassR`. -/
noncomputable def longRosserStopMassR (upper : Bool)
    (cut : Finset ℕ → Bool) (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  if hP : P.Nonempty then
    let b := P.min' hP
    let U := P.erase b
    (1 - g b) * longRosserStopMassR upper cut g U +
      longRosserNewStopMassR upper cut g b U
  else 0
termination_by P.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (P.min'_mem hP)

@[simp]
theorem longRosserWeightedDensityR_empty (upper : Bool)
    (cut : Finset ℕ → Bool) (g : ℕ → ℝ) :
    longRosserWeightedDensityR upper cut g ∅ = 1 := by
  simp [longRosserWeightedDensityR, longRosserWeight]

@[simp]
theorem longRosserStopMassR_empty (upper : Bool)
    (cut : Finset ℕ → Bool) (g : ℕ → ℝ) :
    longRosserStopMassR upper cut g ∅ = 0 := by
  rw [longRosserStopMassR]
  simp

private theorem longRosserStopMassR_insert_min
    (upper : Bool) (cut : Finset ℕ → Bool) (g : ℕ → ℝ)
    {b : ℕ} {U : Finset ℕ} (hb : b ∉ U)
    (hmin : ∀ u ∈ U, b ≤ u) :
    longRosserStopMassR upper cut g (insert b U) =
      (1 - g b) * longRosserStopMassR upper cut g U +
        longRosserNewStopMassR upper cut g b U := by
  have hne : (insert b U).Nonempty := Finset.insert_nonempty b U
  have hmin' : (insert b U).min' hne = b := by
    rw [Finset.min'_eq_iff]
    exact ⟨Finset.mem_insert_self b U, by
      intro u hu
      rw [Finset.mem_insert] at hu
      rcases hu with rfl | hu
      · exact le_rfl
      · exact hmin u hu⟩
  rw [longRosserStopMassR]
  simp only [dif_pos hne, hmin', Finset.erase_insert hb]

private theorem longRosserWeightedDensityR_insert_min
    (upper : Bool) (cut : Finset ℕ → Bool) (g : ℕ → ℝ)
    {b : ℕ} {U : Finset ℕ} (hb : b ∉ U)
    (hmin : ∀ u ∈ U, b ≤ u) :
    longRosserWeightedDensityR upper cut g (insert b U) =
      (1 - g b) * longRosserWeightedDensityR upper cut g U +
        g b * ∑ T ∈ U.powerset,
          if longRosserRho upper cut (insert b T) = false then
            (longRosserWeight upper cut T : ℝ) * ∏ p ∈ T, g p
          else 0 := by
  simp only [longRosserWeightedDensityR, longRosserWeight]
  rw [Finset.sum_powerset_insert hb, ← Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hTU
  have hTsub : T ⊆ U := Finset.mem_powerset.mp hTU
  have hbT : b ∉ T := Finset.notMem_mono hTsub hb
  rw [longPrefixWeight_insert_min (longRosserRho upper cut) hbT
    (fun u hu ↦ hmin u (hTsub hu))]
  rw [Finset.prod_insert hbT]
  by_cases hrho : longRosserRho upper cut (insert b T) = true
  · simp [hrho]
    ring
  · have hrhoFalse : longRosserRho upper cut (insert b T) = false :=
      Bool.eq_false_of_not_eq_true hrho
    simp [hrhoFalse]
    ring

private theorem longRosserWeight_nonneg_of_upper_stop
    {cut : Finset ℕ → Bool} {b : ℕ} {T : Finset ℕ}
    (hbT : b ∉ T)
    (hstop : longRosserRho true cut (insert b T) = false) :
    0 ≤ longRosserWeight true cut T := by
  apply longPrefixWeight_nonneg_of_even
  have hpar := longRosserRho_false_parity
    (upper := true) (cut := cut) (T := insert b T) hstop
  rw [Finset.card_insert_of_notMem hbT] at hpar
  rw [Nat.even_iff]
  exact Nat.succ_mod_two_eq_one_iff.mp
    (by simpa [Nat.succ_eq_add_one] using hpar)

private theorem longRosserWeight_nonpos_of_lower_stop
    {cut : Finset ℕ → Bool} {b : ℕ} {T : Finset ℕ}
    (hbT : b ∉ T)
    (hstop : longRosserRho false cut (insert b T) = false) :
    longRosserWeight false cut T ≤ 0 := by
  apply longPrefixWeight_nonpos_of_odd
  have hpar := longRosserRho_false_parity
    (upper := false) (cut := cut) (T := insert b T) hstop
  rw [Finset.card_insert_of_notMem hbT] at hpar
  rw [← Nat.not_even_iff_odd, Nat.even_iff]
  exact ne_of_eq_of_ne
    (Nat.succ_mod_two_eq_zero_iff.mp
      (by simpa [Nat.succ_eq_add_one] using hpar))
    (by norm_num)

private theorem upper_newStop_signed_eq_abs
    (cut : Finset ℕ → Bool) (g : ℕ → ℝ)
    {b : ℕ} {U : Finset ℕ} (hb : b ∉ U) :
    (∑ T ∈ U.powerset,
        if longRosserRho true cut (insert b T) = false then
          (longRosserWeight true cut T : ℝ) * ∏ p ∈ T, g p
        else 0) =
      ∑ T ∈ U.powerset,
        if longRosserRho true cut (insert b T) = false then
          |(longRosserWeight true cut T : ℝ)| * ∏ p ∈ T, g p
        else 0 := by
  apply Finset.sum_congr rfl
  intro T hTU
  have hbT : b ∉ T :=
    Finset.notMem_mono (Finset.mem_powerset.mp hTU) hb
  by_cases hstop : longRosserRho true cut (insert b T) = false
  · have hnonnegQ := longRosserWeight_nonneg_of_upper_stop hbT hstop
    have hnonnegR : (0 : ℝ) ≤ longRosserWeight true cut T := by
      exact_mod_cast hnonnegQ
    simp [hstop, abs_of_nonneg hnonnegR]
  · simp [hstop]

private theorem lower_newStop_neg_signed_eq_abs
    (cut : Finset ℕ → Bool) (g : ℕ → ℝ)
    {b : ℕ} {U : Finset ℕ} (hb : b ∉ U) :
    -(∑ T ∈ U.powerset,
        if longRosserRho false cut (insert b T) = false then
          (longRosserWeight false cut T : ℝ) * ∏ p ∈ T, g p
        else 0) =
      ∑ T ∈ U.powerset,
        if longRosserRho false cut (insert b T) = false then
          |(longRosserWeight false cut T : ℝ)| * ∏ p ∈ T, g p
        else 0 := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro T hTU
  have hbT : b ∉ T :=
    Finset.notMem_mono (Finset.mem_powerset.mp hTU) hb
  by_cases hstop : longRosserRho false cut (insert b T) = false
  · have hnonposQ := longRosserWeight_nonpos_of_lower_stop hbT hstop
    have hnonposR : (longRosserWeight false cut T : ℝ) ≤ 0 := by
      exact_mod_cast hnonposQ
    simp [hstop, abs_of_nonpos hnonposR]
  · simp [hstop]

/-- Exact upper Rosser fundamental-lemma identity: the excess of the upper
local sum over the Euler product is precisely the unsigned mass of the first
prefix at which the beta rule stops. -/
theorem longRosserWeightedDensityR_upper_sub_product
    (cut : Finset ℕ → Bool) (g : ℕ → ℝ) (P : Finset ℕ) :
    longRosserWeightedDensityR true cut g P -
        ∏ p ∈ P, (1 - g p) =
      longRosserStopMassR true cut g P := by
  induction P using Finset.induction_on_min with
  | empty => simp
  | insert b U hmin ih =>
      have hb : b ∉ U := by
        intro hb
        have := hmin b hb
        omega
      rw [longRosserWeightedDensityR_insert_min true cut g hb
          (fun u hu ↦ (hmin u hu).le),
        longRosserStopMassR_insert_min true cut g hb
          (fun u hu ↦ (hmin u hu).le),
        Finset.prod_insert hb, ← ih,
        longRosserNewStopMassR,
        upper_newStop_signed_eq_abs cut g hb]
      ring

/-- Exact lower Rosser fundamental-lemma identity: the deficit of the lower
local sum from the Euler product is the corresponding unsigned first-stop
mass. -/
theorem product_sub_longRosserWeightedDensityR_lower
    (cut : Finset ℕ → Bool) (g : ℕ → ℝ) (P : Finset ℕ) :
    (∏ p ∈ P, (1 - g p)) -
        longRosserWeightedDensityR false cut g P =
      longRosserStopMassR false cut g P := by
  induction P using Finset.induction_on_min with
  | empty => simp
  | insert b U hmin ih =>
      have hb : b ∉ U := by
        intro hb
        have := hmin b hb
        omega
      rw [longRosserWeightedDensityR_insert_min false cut g hb
          (fun u hu ↦ (hmin u hu).le),
        longRosserStopMassR_insert_min false cut g hb
          (fun u hu ↦ (hmin u hu).le),
        Finset.prod_insert hb, ← ih,
        longRosserNewStopMassR,
        ← lower_newStop_neg_signed_eq_abs cut g hb]
      ring

/-- The stopped-prefix mass is nonnegative for genuine local probabilities. -/
theorem longRosserStopMassR_nonneg
    (upper : Bool) (cut : Finset ℕ → Bool) {g : ℕ → ℝ}
    {P : Finset ℕ} (hg0 : ∀ p ∈ P, 0 ≤ g p)
    (hg1 : ∀ p ∈ P, g p ≤ 1) :
    0 ≤ longRosserStopMassR upper cut g P := by
  induction P using Finset.induction_on_min with
  | empty => simp
  | insert b U hmin ih =>
      have hb : b ∉ U := by
        intro hb
        have := hmin b hb
        omega
      rw [longRosserStopMassR_insert_min upper cut g hb
        (fun u hu ↦ (hmin u hu).le)]
      apply add_nonneg
      · exact mul_nonneg (sub_nonneg.mpr (hg1 b (by simp)))
          (ih (fun p hp ↦ hg0 p (by simp [hp]))
            (fun p hp ↦ hg1 p (by simp [hp])))
      · unfold longRosserNewStopMassR
        apply mul_nonneg (hg0 b (by simp))
        apply Finset.sum_nonneg
        intro T hTU
        split_ifs
        · apply mul_nonneg (abs_nonneg _)
          apply Finset.prod_nonneg
          intro p hp
          exact hg0 p (by
            have hTU' := Finset.mem_powerset.mp hTU
            exact Finset.mem_insert_of_mem (hTU' hp))
        · exact le_rfl

private theorem longRosserNewStopMassR_le_elementaryTail
    (upper : Bool) (cut : Finset ℕ → Bool) {g : ℕ → ℝ}
    {b : ℕ} {U : Finset ℕ} {K : ℕ}
    (hg0 : 0 ≤ g b) (hgU : ∀ p ∈ U, 0 ≤ g p)
    (hcard : ∀ T ∈ U.powerset,
      longRosserRho upper cut (insert b T) = false → K ≤ T.card) :
    longRosserNewStopMassR upper cut g b U ≤
      g b * elementaryTail U g K := by
  unfold longRosserNewStopMassR elementaryTail
  apply mul_le_mul_of_nonneg_left _ hg0
  apply Finset.sum_le_sum
  intro T hTU
  by_cases hstop : longRosserRho upper cut (insert b T) = false
  · have hweight := longRosserWeight_unit upper cut U T hTU
    have hweightR : |(longRosserWeight upper cut T : ℝ)| ≤ 1 := by
      exact_mod_cast hweight
    rw [if_pos hstop, if_pos (hcard T hTU hstop)]
    have hprod0 : 0 ≤ ∏ p ∈ T, g p := by
      apply Finset.prod_nonneg
      intro p hp
      exact hgU p ((Finset.mem_powerset.mp hTU) hp)
    calc
      |(longRosserWeight upper cut T : ℝ)| * ∏ p ∈ T, g p ≤
          1 * ∏ p ∈ T, g p :=
        mul_le_mul_of_nonneg_right hweightR hprod0
      _ = ∏ p ∈ T, g p := one_mul _
  · rw [if_neg hstop]
    by_cases hKT : K ≤ T.card
    · rw [if_pos hKT]
      apply Finset.prod_nonneg
      intro p hp
      exact hgU p ((Finset.mem_powerset.mp hTU) hp)
    · rw [if_neg hKT]

/-- A recursively unfolded majorant for all stopped prefixes.  Unlike the exact
mass, it forgets whether an earlier prefix has already stopped; this only
increases the nonnegative sum and makes the remaining analytic estimate
factorable. -/
noncomputable def longRosserStopEnvelopeR (upper : Bool)
    (cut : Finset ℕ → Bool) (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  if hP : P.Nonempty then
    let b := P.min' hP
    let U := P.erase b
    (1 - g b) * longRosserStopEnvelopeR upper cut g U +
      g b * ∑ T ∈ U.powerset,
        if longRosserRho upper cut (insert b T) = false then
          ∏ p ∈ T, g p
        else 0
  else 0
termination_by P.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (P.min'_mem hP)

@[simp]
theorem longRosserStopEnvelopeR_empty (upper : Bool)
    (cut : Finset ℕ → Bool) (g : ℕ → ℝ) :
    longRosserStopEnvelopeR upper cut g ∅ = 0 := by
  rw [longRosserStopEnvelopeR]
  simp

private theorem longRosserStopEnvelopeR_insert_min
    (upper : Bool) (cut : Finset ℕ → Bool) (g : ℕ → ℝ)
    {b : ℕ} {U : Finset ℕ} (hb : b ∉ U)
    (hmin : ∀ u ∈ U, b ≤ u) :
    longRosserStopEnvelopeR upper cut g (insert b U) =
      (1 - g b) * longRosserStopEnvelopeR upper cut g U +
        g b * ∑ T ∈ U.powerset,
          if longRosserRho upper cut (insert b T) = false then
            ∏ p ∈ T, g p
          else 0 := by
  have hne : (insert b U).Nonempty := Finset.insert_nonempty b U
  have hmin' : (insert b U).min' hne = b := by
    rw [Finset.min'_eq_iff]
    exact ⟨Finset.mem_insert_self b U, by
      intro u hu
      rw [Finset.mem_insert] at hu
      rcases hu with rfl | hu
      · exact le_rfl
      · exact hmin u hu⟩
  rw [longRosserStopEnvelopeR]
  simp only [dif_pos hne, hmin', Finset.erase_insert hb]

private theorem longRosserNewStopMassR_le_envelopeStep
    (upper : Bool) (cut : Finset ℕ → Bool) {g : ℕ → ℝ}
    {b : ℕ} {U : Finset ℕ}
    (hgb : 0 ≤ g b) (hgU : ∀ p ∈ U, 0 ≤ g p) :
    longRosserNewStopMassR upper cut g b U ≤
      g b * ∑ T ∈ U.powerset,
        if longRosserRho upper cut (insert b T) = false then
          ∏ p ∈ T, g p
        else 0 := by
  unfold longRosserNewStopMassR
  apply mul_le_mul_of_nonneg_left _ hgb
  apply Finset.sum_le_sum
  intro T hTU
  by_cases hstop : longRosserRho upper cut (insert b T) = false
  · simp only [hstop, ↓reduceIte]
    have hweight := longRosserWeight_unit upper cut U T hTU
    have hweightR : |(longRosserWeight upper cut T : ℝ)| ≤ 1 := by
      exact_mod_cast hweight
    have hprod0 : 0 ≤ ∏ p ∈ T, g p := by
      apply Finset.prod_nonneg
      intro p hp
      exact hgU p ((Finset.mem_powerset.mp hTU) hp)
    calc
      |(longRosserWeight upper cut T : ℝ)| * ∏ p ∈ T, g p ≤
          1 * ∏ p ∈ T, g p :=
        mul_le_mul_of_nonneg_right hweightR hprod0
      _ = ∏ p ∈ T, g p := one_mul _
  · simp [hstop]

/-- The exact first-stop mass is bounded by the unfolded stopped-prefix
envelope. -/
theorem longRosserStopMassR_le_envelope
    (upper : Bool) (cut : Finset ℕ → Bool) {g : ℕ → ℝ}
    {P : Finset ℕ} (hg0 : ∀ p ∈ P, 0 ≤ g p)
    (hg1 : ∀ p ∈ P, g p ≤ 1) :
    longRosserStopMassR upper cut g P ≤
      longRosserStopEnvelopeR upper cut g P := by
  induction P using Finset.induction_on_min with
  | empty => simp
  | insert b U hmin ih =>
      have hb : b ∉ U := by
        intro hb
        have := hmin b hb
        omega
      rw [longRosserStopMassR_insert_min upper cut g hb
          (fun u hu ↦ (hmin u hu).le),
        longRosserStopEnvelopeR_insert_min upper cut g hb
          (fun u hu ↦ (hmin u hu).le)]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left
        · exact ih (fun p hp ↦ hg0 p (by simp [hp]))
            (fun p hp ↦ hg1 p (by simp [hp]))
        · exact sub_nonneg.mpr (hg1 b (by simp))
      · exact longRosserNewStopMassR_le_envelopeStep upper cut
          (hg0 b (by simp)) (fun p hp ↦ hg0 p (by simp [hp]))

/-- Primes of the ambient sifting set strictly below the least prime of a
nonempty stopped prefix. -/
def longBelowMinimum (P T : Finset ℕ) : Finset ℕ :=
  if hT : T.Nonempty then P.filter fun p ↦ p < T.min' hT else ∅

/-- Direct stopped-prefix envelope for an arbitrary Boolean stopping rule. -/
noncomputable def longStopEnvelopeDirectR (rho : Finset ℕ → Bool)
    (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  ∑ T ∈ P.powerset,
    if _hT : T.Nonempty then
      if rho T = false then
        (∏ p ∈ T, g p) * ∏ p ∈ longBelowMinimum P T, (1 - g p)
      else 0
    else 0

private theorem longBelowMinimum_insert_outer
    {b : ℕ} {U T : Finset ℕ} (hTU : T ⊆ U)
    (hT : T.Nonempty) (hmin : ∀ u ∈ U, b < u) :
    longBelowMinimum (insert b U) T =
      insert b (longBelowMinimum U T) := by
  have hblt : b < T.min' hT := hmin _ (hTU (T.min'_mem hT))
  unfold longBelowMinimum
  simp only [dif_pos hT, Finset.filter_insert, hblt, ↓reduceIte]

private theorem longBelowMinimum_insert_prefix
    {b : ℕ} {U T : Finset ℕ} (hTU : T ⊆ U)
    (hmin : ∀ u ∈ U, b < u) :
    longBelowMinimum (insert b U) (insert b T) = ∅ := by
  have hne : (insert b T).Nonempty := Finset.insert_nonempty b T
  have hmin' : (insert b T).min' hne = b := by
    rw [Finset.min'_eq_iff]
    exact ⟨Finset.mem_insert_self b T, by
      intro u hu
      rw [Finset.mem_insert] at hu
      rcases hu with rfl | hu
      · exact le_rfl
      · exact (hmin u (hTU hu)).le⟩
  unfold longBelowMinimum
  simp only [dif_pos hne, hmin']
  apply Finset.filter_eq_empty_iff.mpr
  intro p hp
  rw [Finset.mem_insert] at hp
  rcases hp with rfl | hp
  · exact lt_irrefl _
  · exact (hmin p hp).not_gt

private theorem longStopEnvelopeDirectR_insert_min
    (rho : Finset ℕ → Bool) (g : ℕ → ℝ)
    {b : ℕ} {U : Finset ℕ} (hb : b ∉ U)
    (hmin : ∀ u ∈ U, b < u) :
    longStopEnvelopeDirectR rho g (insert b U) =
      (1 - g b) * longStopEnvelopeDirectR rho g U +
        g b * ∑ T ∈ U.powerset,
          if rho (insert b T) = false then ∏ p ∈ T, g p else 0 := by
  unfold longStopEnvelopeDirectR
  rw [Finset.sum_powerset_insert hb, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hTUmem
  have hTU : T ⊆ U := Finset.mem_powerset.mp hTUmem
  have hbT : b ∉ T := Finset.notMem_mono hTU hb
  have hne : (insert b T).Nonempty := Finset.insert_nonempty b T
  rw [Finset.prod_insert hbT, longBelowMinimum_insert_prefix hTU hmin]
  simp only [Finset.prod_empty, mul_one]
  by_cases hT : T.Nonempty
  · have hbBelow : b ∉ longBelowMinimum U T := by
      intro hp
      apply hb
      unfold longBelowMinimum at hp
      rw [dif_pos hT] at hp
      exact (Finset.mem_filter.mp hp).1
    rw [dif_pos hT, dif_pos hne,
      longBelowMinimum_insert_outer hTU hT hmin,
      Finset.prod_insert hbBelow]
    by_cases hstopT : rho T = false <;>
      by_cases hstopBT : rho (insert b T) = false <;>
      simp [hT, hstopT, hstopBT] <;> ring
  · have hTempty := Finset.not_nonempty_iff_eq_empty.mp hT
    subst T
    simp

/-- The recursive Rosser envelope is exactly the direct stopped-prefix sum. -/
theorem longRosserStopEnvelopeR_eq_direct
    (upper : Bool) (cut : Finset ℕ → Bool) (g : ℕ → ℝ)
    (P : Finset ℕ) :
    longRosserStopEnvelopeR upper cut g P =
      longStopEnvelopeDirectR (longRosserRho upper cut) g P := by
  induction P using Finset.induction_on_min with
  | empty => simp [longStopEnvelopeDirectR]
  | insert b U hmin ih =>
      have hb : b ∉ U := by
        intro hb
        have := hmin b hb
        omega
      rw [longRosserStopEnvelopeR_insert_min upper cut g hb
          (fun u hu ↦ (hmin u hu).le),
        longStopEnvelopeDirectR_insert_min
          (longRosserRho upper cut) g hb hmin, ih]

private theorem abs_cast_longRosserWeight_eq_prefixIndicator
    (upper : Bool) (cut : Finset ℕ → Bool) (T : Finset ℕ) :
    |(longRosserWeight upper cut T : ℝ)| =
      if longPrefixAllowed (longRosserRho upper cut) T = true then 1 else 0 := by
  cases hallow : longPrefixAllowed (longRosserRho upper cut) T <;>
    simp [longRosserWeight, longPrefixWeight, hallow]

private theorem longRosserNewStopMassR_eq_firstStopStep
    (upper : Bool) (cut : Finset ℕ → Bool) (g : ℕ → ℝ)
    (b : ℕ) (U : Finset ℕ) :
    longRosserNewStopMassR upper cut g b U =
      g b * ∑ T ∈ U.powerset,
        if longRosserRho upper cut (insert b T) = false ∧
            longPrefixAllowed (longRosserRho upper cut) T = true then
          ∏ p ∈ T, g p
        else 0 := by
  unfold longRosserNewStopMassR
  congr 1
  apply Finset.sum_congr rfl
  intro T hTU
  rw [abs_cast_longRosserWeight_eq_prefixIndicator]
  by_cases hstop : longRosserRho upper cut (insert b T) = false <;>
    by_cases hallow :
      longPrefixAllowed (longRosserRho upper cut) T = true <;>
    simp [hstop, hallow]

/-- Exact direct expansion of the first-stopped-prefix mass.  A nonempty
subset contributes precisely when it is stopped and its predecessor obtained
by deleting the least prime is still allowed.  The complementary product is
over the ambient sieving primes strictly below that first stopped prime. -/
noncomputable def longFirstStopDirectR (upper : Bool)
    (cut : Finset ℕ → Bool) (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  ∑ T ∈ P.powerset,
    if hT : T.Nonempty then
      if longRosserRho upper cut T = false ∧
          longPrefixAllowed (longRosserRho upper cut)
            (T.erase (T.min' hT)) = true then
        (∏ p ∈ T, g p) *
          ∏ p ∈ longBelowMinimum P T, (1 - g p)
      else 0
    else 0

private theorem longFirstStopDirectR_insert_min
    (upper : Bool) (cut : Finset ℕ → Bool) (g : ℕ → ℝ)
    {b : ℕ} {U : Finset ℕ} (hb : b ∉ U)
    (hmin : ∀ u ∈ U, b < u) :
    longFirstStopDirectR upper cut g (insert b U) =
      (1 - g b) * longFirstStopDirectR upper cut g U +
        g b * ∑ T ∈ U.powerset,
          if longRosserRho upper cut (insert b T) = false ∧
              longPrefixAllowed (longRosserRho upper cut) T = true then
            ∏ p ∈ T, g p
          else 0 := by
  unfold longFirstStopDirectR
  rw [Finset.sum_powerset_insert hb, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hTUmem
  have hTU : T ⊆ U := Finset.mem_powerset.mp hTUmem
  have hbT : b ∉ T := Finset.notMem_mono hTU hb
  have hne : (insert b T).Nonempty := Finset.insert_nonempty b T
  have hminBT : (insert b T).min' hne = b := by
    rw [Finset.min'_eq_iff]
    exact ⟨Finset.mem_insert_self b T, by
      intro u hu
      rw [Finset.mem_insert] at hu
      rcases hu with rfl | hu
      · exact le_rfl
      · exact (hmin u (hTU hu)).le⟩
  rw [Finset.prod_insert hbT, longBelowMinimum_insert_prefix hTU hmin]
  simp only [dif_pos hne]
  rw [hminBT, Finset.erase_insert hbT]
  simp only [Finset.prod_empty, mul_one]
  by_cases hT : T.Nonempty
  · have hbBelow : b ∉ longBelowMinimum U T := by
      intro hp
      apply hb
      unfold longBelowMinimum at hp
      rw [dif_pos hT] at hp
      exact (Finset.mem_filter.mp hp).1
    rw [dif_pos hT, longBelowMinimum_insert_outer hTU hT hmin,
      Finset.prod_insert hbBelow]
    by_cases hstopT : longRosserRho upper cut T = false <;>
      by_cases hpredT :
        longPrefixAllowed (longRosserRho upper cut)
          (T.erase (T.min' hT)) = true <;>
      by_cases hstopBT :
        longRosserRho upper cut (insert b T) = false <;>
      by_cases hallowT :
        longPrefixAllowed (longRosserRho upper cut) T = true <;>
      simp [hT, hstopT, hpredT, hstopBT, hallowT] <;> ring
  · have hTempty := Finset.not_nonempty_iff_eq_empty.mp hT
    subst T
    simp

/-- The recursively defined Rosser stop mass is exactly the finite direct sum
over first stopped decreasing prime prefixes. -/
theorem longRosserStopMassR_eq_firstStopDirectR
    (upper : Bool) (cut : Finset ℕ → Bool) (g : ℕ → ℝ)
    (P : Finset ℕ) :
    longRosserStopMassR upper cut g P =
      longFirstStopDirectR upper cut g P := by
  induction P using Finset.induction_on_min with
  | empty => simp [longFirstStopDirectR]
  | insert b U hmin ih =>
      have hb : b ∉ U := by
        intro hb
        have := hmin b hb
        omega
      rw [longRosserStopMassR_insert_min upper cut g hb
          (fun u hu ↦ (hmin u hu).le),
        longRosserNewStopMassR_eq_firstStopStep,
        longFirstStopDirectR_insert_min upper cut g hb hmin, ih]

private theorem longFirstStop_product_split
    {P T : Finset ℕ} (_hTP : T ⊆ P) (hT : T.Nonempty)
    {g : ℕ → ℝ} (hpos : ∀ p ∈ P, 0 < 1 - g p) :
    ((∏ p ∈ T, g p) *
        ∏ p ∈ longBelowMinimum P T, (1 - g p)) /
        (∏ p ∈ P, (1 - g p)) =
      (∏ p ∈ T, g p) /
        (∏ p ∈ P.filter fun p ↦ T.min' hT ≤ p, (1 - g p)) := by
  let B := longBelowMinimum P T
  let A := P.filter fun p ↦ T.min' hT ≤ p
  have hBA : P = B ∪ A := by
    ext p
    simp only [B, A, longBelowMinimum, dif_pos hT, Finset.mem_union,
      Finset.mem_filter]
    constructor
    · intro hpP
      rcases lt_or_ge p (T.min' hT) with hp | hp
      · exact Or.inl ⟨hpP, hp⟩
      · exact Or.inr ⟨hpP, hp⟩
    · rintro (⟨hpP, _⟩ | ⟨hpP, _⟩) <;> exact hpP
  have hdisj : Disjoint B A := by
    rw [Finset.disjoint_left]
    intro p hpB hpA
    have hpB' : p < T.min' hT := by
      change p ∈ longBelowMinimum P T at hpB
      unfold longBelowMinimum at hpB
      rw [dif_pos hT] at hpB
      exact (Finset.mem_filter.mp hpB).2
    have hpA' : T.min' hT ≤ p := (Finset.mem_filter.mp hpA).2
    omega
  have hdenB : (∏ p ∈ B, (1 - g p)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (hpos p (by
      rw [hBA]
      exact Finset.mem_union_left _ hp)).ne'
  have hbelow : longBelowMinimum P T = B := rfl
  have habove : P.filter (fun p ↦ T.min' hT ≤ p) = A := rfl
  rw [hbelow, habove, hBA, Finset.prod_union hdisj]
  change ((∏ p ∈ T, g p) * ∏ p ∈ B, (1 - g p)) /
      ((∏ p ∈ B, (1 - g p)) * ∏ p ∈ A, (1 - g p)) = _
  rw [mul_comm (∏ p ∈ T, g p) (∏ p ∈ B, (1 - g p))]
  rw [mul_div_mul_left _ _ hdenB]

/-- The exact normalized first-stop sum.  Each stopped prefix is weighted by
the inverse Euler product on the remaining prime interval at and above its
least prime. -/
noncomputable def longFirstStopNormalizedR (upper : Bool)
    (cut : Finset ℕ → Bool) (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  ∑ T ∈ P.powerset,
    if hT : T.Nonempty then
      if longRosserRho upper cut T = false ∧
          longPrefixAllowed (longRosserRho upper cut)
            (T.erase (T.min' hT)) = true then
        (∏ p ∈ T, g p) *
          (∏ p ∈ P.filter fun p ↦ T.min' hT ≤ p, (1 - g p))⁻¹
      else 0
    else 0

/-- Dividing the stopped-prefix mass by the full local Euler product gives
the exact normalized first-stop sum. -/
theorem longRosserStopMassR_div_product_eq_normalized
    (upper : Bool) (cut : Finset ℕ → Bool) {g : ℕ → ℝ}
    {P : Finset ℕ} (hg1 : ∀ p ∈ P, g p < 1) :
    longRosserStopMassR upper cut g P /
        (∏ p ∈ P, (1 - g p)) =
      longFirstStopNormalizedR upper cut g P := by
  rw [longRosserStopMassR_eq_firstStopDirectR]
  unfold longFirstStopDirectR longFirstStopNormalizedR
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro T hTPower
  by_cases hT : T.Nonempty
  · by_cases hfirst : longRosserRho upper cut T = false ∧
        longPrefixAllowed (longRosserRho upper cut)
          (T.erase (T.min' hT)) = true
    · simp only [dif_pos hT, if_pos hfirst]
      rw [longFirstStop_product_split
        (Finset.mem_powerset.mp hTPower) hT
          (fun p hp ↦ sub_pos.mpr (hg1 p hp)), div_eq_mul_inv]
    · simp [hT, hfirst]
  · simp [hT]

/-! ### A sharp dimension-one Mertens factor -/

/-- The half-open prime range `[m,z)` is exactly the difference between the
two closed natural prime ranges with endpoints shifted down by one. -/
theorem dimensionPrimeRange_eq_sdiff {m z : ℕ} :
    dimensionPrimeRange m z =
      primesUpTo (z - 1) \ primesUpTo (m - 1) := by
  ext p
  simp only [mem_dimensionPrimeRange, Finset.mem_sdiff, mem_primesUpTo]
  constructor
  · rintro ⟨hp, hmp, hpz⟩
    exact ⟨⟨hp, Nat.le_sub_one_of_lt hpz⟩, fun h ↦ by
      have hp_le := h.2
      have hmpos : 0 < m :=
        lt_of_lt_of_le hp.pos (hp_le.trans (Nat.sub_le m 1))
      have : p < m := Nat.lt_of_le_sub_one hmpos hp_le
      omega⟩
  · rintro ⟨⟨hp, hpz⟩, hpm⟩
    have hmp : m ≤ p := by
      by_contra h
      apply hpm
      exact ⟨hp, Nat.le_sub_one_of_lt (Nat.lt_of_not_ge h)⟩
    have hzpos : 0 < z :=
      lt_of_lt_of_le hp.pos (hpz.trans (Nat.sub_le z 1))
    exact ⟨hp, hmp, Nat.lt_of_le_sub_one hzpos hpz⟩

private theorem primesUpTo_sub_one_subset {m z : ℕ} (hmz : m ≤ z) :
    primesUpTo (m - 1) ⊆ primesUpTo (z - 1) := by
  intro p hp
  rw [mem_primesUpTo] at hp ⊢
  exact ⟨hp.1, hp.2.trans (Nat.sub_le_sub_right hmz 1)⟩

/-- Exact multiplicative decomposition of the Mertens product at half-open
natural endpoints. -/
theorem primeMertensProduct_mul_dimensionPrimeRange {m z : ℕ}
    (hmz : m ≤ z) :
    primeMertensProduct (m - 1) *
        (∏ p ∈ dimensionPrimeRange m z, (1 - 1 / (p : ℝ))) =
      primeMertensProduct (z - 1) := by
  rw [dimensionPrimeRange_eq_sdiff]
  unfold primeMertensProduct
  rw [mul_comm, Finset.prod_sdiff (primesUpTo_sub_one_subset hmz)]

/-- Positivity of the finite Mertens product past its first prime. -/
theorem primeMertensProduct_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < primeMertensProduct N := by
  rw [primeMertensProduct_eq_exp_error hN]
  exact div_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))

/-- Exact dimension-one Euler-factor ratio on the half-open interval `[m,z)`.
This is the constant-one replacement for the coarse dimension-two bound. -/
theorem dimensionOneEulerProduct_eq_ratio {m z : ℕ}
    (hm : 3 ≤ m) (hmz : m ≤ z) :
    (∏ p ∈ dimensionPrimeRange m z, (1 - 1 / (p : ℝ))⁻¹) =
      primeMertensProduct (m - 1) / primeMertensProduct (z - 1) := by
  rw [Finset.prod_inv_distrib]
  have hm2 : 2 ≤ m - 1 := by omega
  have hz2 : 2 ≤ z - 1 := by omega
  have hmul := primeMertensProduct_mul_dimensionPrimeRange hmz
  have hmpos := primeMertensProduct_pos hm2
  have hzpos := primeMertensProduct_pos hz2
  have hP : (∏ p ∈ dimensionPrimeRange m z,
      (1 - 1 / (p : ℝ))) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul
    exact hzpos.ne' hmul.symm
  rw [div_eq_mul_inv]
  field_simp
  nlinarith

/-- Exact Mertens-error expression for the dimension-one interval factor. -/
theorem dimensionOneEulerProduct_eq_expError {m z : ℕ}
    (hm : 3 ≤ m) (hmz : m ≤ z) :
    (∏ p ∈ dimensionPrimeRange m z, (1 - 1 / (p : ℝ))⁻¹) =
      Real.exp (Mertens.E₃ (m - 1 : ℕ) - Mertens.E₃ (z - 1 : ℕ)) *
        (Real.log (z - 1 : ℕ) / Real.log (m - 1 : ℕ)) := by
  rw [dimensionOneEulerProduct_eq_ratio hm hmz]
  have hm2 : 2 ≤ m - 1 := by omega
  have hz2 : 2 ≤ z - 1 := by omega
  rw [primeMertensProduct_eq_exp_error hm2,
    primeMertensProduct_eq_exp_error hz2]
  have hlogm : Real.log ((m - 1 : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < m - 1 by omega)))
  have hlogz : Real.log ((z - 1 : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < z - 1 by omega)))
  have heuler : Real.exp (-Real.eulerMascheroniConstant) ≠ 0 :=
    (Real.exp_pos _).ne'
  rw [Real.exp_sub]
  field_simp

/-- Explicit asymptotically sharp upper Mertens factor.  Its exponential
multiplier tends to one as the lower endpoint tends to infinity. -/
theorem dimensionOneEulerProduct_le_expError {m z : ℕ}
    (hm : 3 ≤ m) (hmz : m ≤ z) :
    (∏ p ∈ dimensionPrimeRange m z, (1 - 1 / (p : ℝ))⁻¹) ≤
      Real.exp
          (thirdMertensErrorConstant / Real.log (m - 1 : ℕ) +
            thirdMertensErrorConstant / Real.log (z - 1 : ℕ)) *
        (Real.log (z - 1 : ℕ) / Real.log (m - 1 : ℕ)) := by
  rw [dimensionOneEulerProduct_eq_expError hm hmz]
  have hm2 : (2 : ℝ) ≤ (m - 1 : ℕ) := by
    exact_mod_cast (show 2 ≤ m - 1 by omega)
  have hz2 : (2 : ℝ) ≤ (z - 1 : ℕ) := by
    exact_mod_cast (show 2 ≤ z - 1 by omega)
  have hmerr := thirdMertensErrorConstant_spec hm2
  have hzerr := thirdMertensErrorConstant_spec hz2
  have herr : Mertens.E₃ ((m - 1 : ℕ) : ℝ) -
        Mertens.E₃ ((z - 1 : ℕ) : ℝ) ≤
      thirdMertensErrorConstant / Real.log ((m - 1 : ℕ) : ℝ) +
        thirdMertensErrorConstant / Real.log ((z - 1 : ℕ) : ℝ) := by
    have hmupper : Mertens.E₃ ((m - 1 : ℕ) : ℝ) ≤
        thirdMertensErrorConstant / Real.log ((m - 1 : ℕ) : ℝ) :=
      (le_abs_self _).trans hmerr
    have hzlower : -Mertens.E₃ ((z - 1 : ℕ) : ℝ) ≤
        thirdMertensErrorConstant / Real.log ((z - 1 : ℕ) : ℝ) :=
      (neg_le_abs _).trans hzerr
    linarith
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr herr)
    (div_nonneg
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ z - 1 by omega)))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m - 1 by omega))))

/-- A lower-endpoint-only multiplier for the sharp dimension-one interval
Euler-product estimate. -/
noncomputable def dimensionOneMertensMultiplier (m : ℕ) : ℝ :=
  Real.exp
      (2 * thirdMertensErrorConstant / Real.log ((m - 1 : ℕ) : ℝ)) *
    (Real.log (m : ℝ) / Real.log ((m - 1 : ℕ) : ℝ))

/-- Uniform constant-one dimension-one bound in the form needed for stopped
Rosser chains: the multiplier depends only on the lower endpoint `m`. -/
theorem dimensionOneEulerProduct_le_multiplier {m z : ℕ}
    (hm : 3 ≤ m) (hmz : m ≤ z) :
    (∏ p ∈ dimensionPrimeRange m z, (1 - 1 / (p : ℝ))⁻¹) ≤
      dimensionOneMertensMultiplier m *
        (Real.log (z : ℝ) / Real.log (m : ℝ)) := by
  have hbase := dimensionOneEulerProduct_le_expError hm hmz
  have hMpos : 0 < Real.log (((m - 1 : ℕ) : ℝ)) :=
    Real.log_pos (by exact_mod_cast (show 1 < m - 1 by omega))
  have hZpos : 0 < Real.log (((z - 1 : ℕ) : ℝ)) :=
    Real.log_pos (by exact_mod_cast (show 1 < z - 1 by omega))
  have hmLogPos : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hzLogNonneg : 0 ≤ Real.log (z : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  have hlogMZ : Real.log (((m - 1 : ℕ) : ℝ)) ≤
      Real.log (((z - 1 : ℕ) : ℝ)) := by
    apply Real.log_le_log
    · exact_mod_cast (show 0 < m - 1 by omega)
    · exact_mod_cast Nat.sub_le_sub_right hmz 1
  have herrLe :
      thirdMertensErrorConstant / Real.log ((m - 1 : ℕ) : ℝ) +
          thirdMertensErrorConstant / Real.log ((z - 1 : ℕ) : ℝ) ≤
        2 * thirdMertensErrorConstant / Real.log ((m - 1 : ℕ) : ℝ) := by
    have hdiv := div_le_div_of_nonneg_left
      thirdMertensErrorConstant_nonneg hMpos hlogMZ
    calc
      thirdMertensErrorConstant / Real.log ((m - 1 : ℕ) : ℝ) +
          thirdMertensErrorConstant / Real.log ((z - 1 : ℕ) : ℝ) ≤
          thirdMertensErrorConstant / Real.log ((m - 1 : ℕ) : ℝ) +
            thirdMertensErrorConstant / Real.log ((m - 1 : ℕ) : ℝ) :=
        add_le_add_right hdiv _
      _ = 2 * thirdMertensErrorConstant /
          Real.log ((m - 1 : ℕ) : ℝ) := by ring
  have hratio :
      Real.log ((z - 1 : ℕ) : ℝ) / Real.log ((m - 1 : ℕ) : ℝ) ≤
        (Real.log (m : ℝ) / Real.log ((m - 1 : ℕ) : ℝ)) *
          (Real.log (z : ℝ) / Real.log (m : ℝ)) := by
    calc
      Real.log ((z - 1 : ℕ) : ℝ) / Real.log ((m - 1 : ℕ) : ℝ) ≤
          Real.log (z : ℝ) / Real.log ((m - 1 : ℕ) : ℝ) := by
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (by exact_mod_cast (show 0 < z - 1 by omega)) (by
            exact_mod_cast (show z - 1 ≤ z by omega))) hMpos.le
      _ = (Real.log (m : ℝ) / Real.log ((m - 1 : ℕ) : ℝ)) *
          (Real.log (z : ℝ) / Real.log (m : ℝ)) := by
        field_simp
  calc
    (∏ p ∈ dimensionPrimeRange m z, (1 - 1 / (p : ℝ))⁻¹) ≤
        Real.exp
            (thirdMertensErrorConstant / Real.log (m - 1 : ℕ) +
              thirdMertensErrorConstant / Real.log (z - 1 : ℕ)) *
          (Real.log (z - 1 : ℕ) / Real.log (m - 1 : ℕ)) := hbase
    _ ≤ Real.exp
          (2 * thirdMertensErrorConstant / Real.log ((m - 1 : ℕ) : ℝ)) *
        ((Real.log (m : ℝ) / Real.log ((m - 1 : ℕ) : ℝ)) *
          (Real.log (z : ℝ) / Real.log (m : ℝ))) := by
      exact mul_le_mul (Real.exp_le_exp.mpr herrLe) hratio
        (div_nonneg hZpos.le hMpos.le) (Real.exp_nonneg _)
    _ = dimensionOneMertensMultiplier m *
        (Real.log (z : ℝ) / Real.log (m : ℝ)) := by
      simp only [dimensionOneMertensMultiplier]
      ring

private theorem tendsto_nat_sub_one_atTop :
    Tendsto (fun n : ℕ ↦ n - 1) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (b + 1)] with n hn
  omega

private theorem tendsto_log_nat_sub_one_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (((n - 1 : ℕ) : ℝ))) atTop atTop := by
  exact Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp tendsto_nat_sub_one_atTop)

private theorem tendsto_nat_div_sub_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h := tendsto_add_mul_div_add_mul_atTop_nhds
    (𝕜 := ℝ) 0 (-1) 1 (d := 1) one_ne_zero
  have h' : Tendsto
      (fun n : ℕ ↦ (0 + 1 * (n : ℝ)) / (-1 + 1 * (n : ℝ)))
      atTop (𝓝 1) := by simpa using h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [zero_add, one_mul, Nat.cast_sub hn, Nat.cast_one]
  ring

private theorem tendsto_log_nat_div_sub_one :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
  have h := (Real.continuousAt_log one_ne_zero).tendsto.comp
    tendsto_nat_div_sub_one
  change Tendsto (fun n : ℕ ↦
    Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ))) atTop
      (𝓝 (Real.log 1)) at h
  simpa only [Real.log_one] using h

private theorem tendsto_log_ratio_nat_sub_one :
    Tendsto (fun n : ℕ ↦
      Real.log (n : ℝ) / Real.log ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦
      (Real.log ((n - 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_nat_sub_one_atTop
  have hsmall : Tendsto (fun n : ℕ ↦
      Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) *
        (Real.log ((n - 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_log_nat_div_sub_one.mul hinv
  have hone := (tendsto_const_nhds : Tendsto
    (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).add hsmall
  have hone' : Tendsto (fun n : ℕ ↦
      1 + Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) *
        (Real.log ((n - 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using hone
  apply hone'.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnm0 : (((n - 1 : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast (show n - 1 ≠ 0 by omega)
  have hlogm : Real.log (((n - 1 : ℕ) : ℝ)) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < n - 1 by omega)))
  rw [Real.log_div hn0 hnm0]
  field_simp
  ring

/-- The explicit dimension-one Mertens multiplier converges to the sharp
constant one as its lower prime endpoint tends to infinity. -/
theorem tendsto_dimensionOneMertensMultiplier :
    Tendsto dimensionOneMertensMultiplier atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦
      (Real.log ((n - 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_nat_sub_one_atTop
  have herr : Tendsto (fun n : ℕ ↦
      2 * thirdMertensErrorConstant /
        Real.log ((n - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      hinv.const_mul (2 * thirdMertensErrorConstant)
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp
      (2 * thirdMertensErrorConstant /
        Real.log ((n - 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp herr
    change Tendsto (fun n : ℕ ↦ Real.exp
      (2 * thirdMertensErrorConstant /
        Real.log ((n - 1 : ℕ) : ℝ))) atTop (𝓝 (Real.exp 0)) at h
    simpa only [Real.exp_zero] using h
  change Tendsto (fun n : ℕ ↦
    Real.exp
        (2 * thirdMertensErrorConstant / Real.log ((n - 1 : ℕ) : ℝ)) *
      (Real.log (n : ℝ) / Real.log ((n - 1 : ℕ) : ℝ))) atTop (𝓝 1)
  simpa using hexp.mul tendsto_log_ratio_nat_sub_one

/-- Uniform sharp dimension-one Mertens ratio: for every positive `η`, once
the lower endpoint is large, all larger upper endpoints have multiplier at
most `1+η`. -/
theorem eventually_dimensionOneEulerProduct_le_one_add
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, 3 ≤ m ∧
      ∀ z : ℕ, m ≤ z →
        (∏ p ∈ dimensionPrimeRange m z, (1 - 1 / (p : ℝ))⁻¹) ≤
          (1 + η) * (Real.log (z : ℝ) / Real.log (m : ℝ)) := by
  have hmult := tendsto_dimensionOneMertensMultiplier.eventually
    (Iio_mem_nhds (show (1 : ℝ) < 1 + η by linarith))
  filter_upwards [eventually_ge_atTop 3, hmult] with m hm hmult
  refine ⟨hm, fun z hmz ↦ (dimensionOneEulerProduct_le_multiplier hm hmz).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hmult.le
    (div_nonneg
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega)))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))))

private theorem dimensionPrimeRange_filter_ge
    {w z m : ℕ} (hwm : w ≤ m) :
    (dimensionPrimeRange w z).filter (m ≤ ·) =
      dimensionPrimeRange m z := by
  ext p
  simp only [Finset.mem_filter, mem_dimensionPrimeRange]
  constructor
  · rintro ⟨⟨hp, hwp, hpz⟩, hmp⟩
    exact ⟨hp, hmp, hpz⟩
  · rintro ⟨hp, hmp, hpz⟩
    exact ⟨⟨hp, hwm.trans hmp, hpz⟩, hmp⟩

/-- A beta cutoff cannot first stop before cardinality `K` when every sieving
prime is at most `z` and `z^(K+beta)` is still strictly below the level. -/
theorem longBetaFirstStop_card_ge
    {D beta z K : ℕ} (upper : Bool) {P T : Finset ℕ}
    (hz : 1 ≤ z) (hPz : ∀ p ∈ P, p ≤ z)
    (hlevel : z ^ (K + beta) < D)
    (hTP : T ⊆ P) (hT : T.Nonempty)
    (hstop : longRosserRho upper (longBetaRosserCut D beta) T = false) :
    K ≤ T.card := by
  by_contra hcard
  have hexact := longBetaRosserWeight_eq_exact_of_card_lt
    hz hPz hlevel hTP (by omega) upper
  have hnotAllowed : longPrefixAllowed
      (longRosserRho upper (longBetaRosserCut D beta)) T = false := by
    rw [longPrefixAllowed, dif_pos hT]
    simp [hstop]
  have hzero : longRosserWeight upper (longBetaRosserCut D beta) T = 0 := by
    simp [longRosserWeight, longPrefixWeight, hnotAllowed]
  rw [hzero] at hexact
  exact pow_ne_zero T.card (by norm_num : (-1 : ℚ) ≠ 0) hexact.symm

/-- Every prime in a first-stopped beta prefix belongs to the logarithmic
tail dictated by the cardinality of that prefix. -/
theorem longBetaFirstStop_subset_logPrimeTail
    {D beta z : ℕ} (upper : Bool) {T : Finset ℕ}
    (hD : 1 < D) (hbeta : 2 ≤ beta) (hz : 2 ≤ z)
    (hlevel : (beta : ℝ) * Real.log z ≤ Real.log D)
    (hT : T.Nonempty) (hTz : T ⊆ dimensionPrimeRange 2 z)
    (hstop : longRosserRho upper (longBetaRosserCut D beta) T = false)
    (hpred : longPrefixAllowed
      (longRosserRho upper (longBetaRosserCut D beta))
        (T.erase (T.min' hT)) = true) :
    T ⊆ logPrimeTail z T.card
      (((beta - 1 : ℕ) : ℝ) / beta) := by
  have hminLog := longBetaFirstStop_min_log_primesBelow upper hD hbeta hz
    hlevel hT hTz hstop hpred
  intro p hpT
  have hpData := mem_dimensionPrimeRange.mp (hTz hpT)
  apply mem_logPrimeTail.mpr
  refine ⟨hpData.1, hpData.2.1, hpData.2.2, hminLog.trans ?_⟩
  have hminPos : (0 : ℝ) < T.min' hT := by
    exact_mod_cast (mem_dimensionPrimeRange.mp
      (hTz (T.min'_mem hT))).1.pos
  have hminLe : (T.min' hT : ℝ) ≤ p := by
    exact_mod_cast Finset.min'_le T p hpT
  exact Real.log_le_log hminPos hminLe

/-- The remaining Euler product above the least prime of a first-stopped
prefix is bounded by the dimension-two constant times a geometric factor in
the prefix cardinality. -/
theorem longBetaFirstStop_eulerFactor_le
    (ν : ℕ → ℕ) {D beta z : ℕ} (upper : Bool) {T : Finset ℕ}
    (hD : 1 < D) (hbeta : 2 ≤ beta) (hz : 2 ≤ z)
    (hlevel : (beta : ℝ) * Real.log z ≤ Real.log D)
    (hνlt : ∀ p ∈ dimensionPrimeRange 2 z, ν p < p)
    (hνtwo : ∀ p ∈ dimensionPrimeRange 2 z, ν p ≤ 2)
    (hT : T.Nonempty) (hTz : T ⊆ dimensionPrimeRange 2 z)
    (hstop : longRosserRho upper (longBetaRosserCut D beta) T = false)
    (hpred : longPrefixAllowed
      (longRosserRho upper (longBetaRosserCut D beta))
        (T.erase (T.min' hT)) = true) :
    (∏ p ∈ (dimensionPrimeRange 2 z).filter
        (fun p ↦ T.min' hT ≤ p),
          (1 - (ν p : ℝ) / (p : ℝ)))⁻¹ ≤
      dimensionTwoEulerConstant *
        ((((beta - 1 : ℕ) : ℝ) / beta)⁻¹ ^ 2) ^ T.card := by
  let m := T.min' hT
  let a : ℝ := (((beta - 1 : ℕ) : ℝ) / beta)
  have hmMem : m ∈ dimensionPrimeRange 2 z := by
    exact hTz (by simpa [m] using T.min'_mem hT)
  have hmData := mem_dimensionPrimeRange.mp hmMem
  have hm2 : 2 ≤ m := hmData.2.1
  have hmz : m ≤ z := hmData.2.2.le
  have hsub : dimensionPrimeRange m z ⊆ dimensionPrimeRange 2 z := by
    intro p hp
    have hpData := mem_dimensionPrimeRange.mp hp
    exact mem_dimensionPrimeRange.mpr
      ⟨hpData.1, hm2.trans hpData.2.1, hpData.2.2⟩
  have hdim := dimensionTwoEulerProduct_le ν hm2 hmz
    (fun p hp ↦ hνlt p (hsub hp))
    (fun p hp ↦ hνtwo p (hsub hp))
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos (by exact_mod_cast (show 0 < beta - 1 by omega))
      (by exact_mod_cast (show 0 < beta by omega))
  have hapow : 0 < a ^ T.card := pow_pos ha _
  have hzlog : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hmlog : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hminLog := longBetaFirstStop_min_log_primesBelow upper hD hbeta hz
    hlevel hT hTz hstop hpred
  have hratio : Real.log (z : ℝ) / Real.log (m : ℝ) ≤
      (a ^ T.card)⁻¹ := by
    rw [div_le_iff₀ hmlog]
    have hdiv : Real.log (z : ℝ) ≤ Real.log (m : ℝ) / a ^ T.card :=
      (le_div_iff₀ hapow).mpr (by simpa [a, m, mul_comm] using hminLog)
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  have hratioSq : (Real.log (z : ℝ) / Real.log (m : ℝ)) ^ 2 ≤
      ((a ^ T.card)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hzlog.le hmlog.le) hratio 2
  have hpowEq : ((a ^ T.card)⁻¹) ^ 2 = (a⁻¹ ^ 2) ^ T.card := by
    simp only [inv_pow, ← pow_mul]
    rw [Nat.mul_comm]
  rw [dimensionPrimeRange_filter_ge hm2, ← Finset.prod_inv_distrib]
  calc
    (∏ p ∈ dimensionPrimeRange m z,
        (1 - (ν p : ℝ) / (p : ℝ))⁻¹) ≤
        dimensionTwoEulerConstant *
          (Real.log (z : ℝ) / Real.log (m : ℝ)) ^ 2 := hdim
    _ ≤ dimensionTwoEulerConstant * ((a ^ T.card)⁻¹) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hratioSq
        dimensionTwoEulerConstant_pos.le
    _ = dimensionTwoEulerConstant * (a⁻¹ ^ 2) ^ T.card := by
      rw [hpowEq]

/-- Proof-independent predicate that a nonempty decreasing prime prefix is
stopped for the first time by the given Rosser rule. -/
def IsLongFirstStopped (upper : Bool) (cut : Finset ℕ → Bool)
    (T : Finset ℕ) : Prop :=
  ∃ hT : T.Nonempty,
    longRosserRho upper cut T = false ∧
      longPrefixAllowed (longRosserRho upper cut)
        (T.erase (T.min' hT)) = true

/-- Characterization of `IsLongFirstStopped` using any chosen proof that the
prefix is nonempty; proof irrelevance removes the witness from the formula. -/
theorem isLongFirstStopped_iff
    (upper : Bool) (cut : Finset ℕ → Bool) {T : Finset ℕ}
    (hT : T.Nonempty) :
    IsLongFirstStopped upper cut T ↔
      longRosserRho upper cut T = false ∧
        longPrefixAllowed (longRosserRho upper cut)
          (T.erase (T.min' hT)) = true := by
  constructor
  · rintro ⟨hT', hstop, hpred⟩
    simpa only using And.intro hstop hpred
  · intro h
    exact ⟨hT, h⟩

/-- First-stopped prefixes of an exact cardinality inside `P`. -/
def longFirstStoppedPrefixes (upper : Bool) (cut : Finset ℕ → Bool)
    (P : Finset ℕ) (r : ℕ) : Finset (Finset ℕ) :=
  by
    classical
    exact (P.powersetCard r).filter (IsLongFirstStopped upper cut)

@[simp]
theorem mem_longFirstStoppedPrefixes
    {upper : Bool} {cut : Finset ℕ → Bool} {P T : Finset ℕ} {r : ℕ} :
    T ∈ longFirstStoppedPrefixes upper cut P r ↔
      T ⊆ P ∧ T.card = r ∧ IsLongFirstStopped upper cut T := by
  classical
  simp only [longFirstStoppedPrefixes, Finset.mem_filter,
    Finset.mem_powersetCard]
  tauto

/-- Cardinality-`r` shell of the normalized first-stop mass. -/
noncomputable def longFirstStopNormalizedShellR (upper : Bool)
    (cut : Finset ℕ → Bool) (g : ℕ → ℝ) (P : Finset ℕ)
    (r : ℕ) : ℝ :=
  ∑ T ∈ P.powersetCard r,
    if hT : T.Nonempty then
      if longRosserRho upper cut T = false ∧
          longPrefixAllowed (longRosserRho upper cut)
            (T.erase (T.min' hT)) = true then
        (∏ p ∈ T, g p) *
          (∏ p ∈ P.filter fun p ↦ T.min' hT ≤ p, (1 - g p))⁻¹
      else 0
    else 0

/-- Exact decomposition of the normalized first-stop mass into cardinality
shells from `0` through `P.card`. -/
theorem longFirstStopNormalizedR_eq_sum_shells
    (upper : Bool) (cut : Finset ℕ → Bool) (g : ℕ → ℝ)
    (P : Finset ℕ) :
    longFirstStopNormalizedR upper cut g P =
      ∑ r ∈ Finset.range (P.card + 1),
        longFirstStopNormalizedShellR upper cut g P r := by
  unfold longFirstStopNormalizedR longFirstStopNormalizedShellR
  exact Finset.sum_powerset P _

/-- Shells below the exact-cardinality threshold vanish identically. -/
theorem longBetaFirstStopNormalizedShellR_eq_zero_of_lt
    (ν : ℕ → ℕ) {D beta z K r : ℕ} (upper : Bool)
    (hz : 2 ≤ z) (hlevel : z ^ (K + beta) < D) (hr : r < K) :
    longFirstStopNormalizedShellR upper (longBetaRosserCut D beta)
      (fun p ↦ (ν p : ℝ) / (p : ℝ)) (dimensionPrimeRange 2 z) r = 0 := by
  unfold longFirstStopNormalizedShellR
  apply Finset.sum_eq_zero
  intro T hTCard
  have hTData := Finset.mem_powersetCard.mp hTCard
  have hTP : T ⊆ dimensionPrimeRange 2 z := hTData.1
  by_cases hT : T.Nonempty
  · by_cases hfirst :
      longRosserRho upper (longBetaRosserCut D beta) T = false ∧
        longPrefixAllowed
          (longRosserRho upper (longBetaRosserCut D beta))
            (T.erase (T.min' hT)) = true
    · have hge := longBetaFirstStop_card_ge upper (by omega)
        (fun p hp ↦ (mem_dimensionPrimeRange.mp hp).2.2.le)
        hlevel hTP hT hfirst.1
      have : K ≤ r := by simpa [hTData.2] using hge
      omega
    · simp [hT, hfirst]
  · simp [hT]

/-- At a fixed cardinality, the total product mass of first-stopped prefixes
is bounded by the corresponding elementary-symmetric Poisson term on the
forced logarithmic prime tail. -/
theorem longBetaFirstStopped_prod_le_poissonTerm
    (ν : ℕ → ℕ) {D beta z r : ℕ} (upper : Bool)
    (hD : 1 < D) (hbeta : 2 ≤ beta) (hz : 2 ≤ z)
    (hlevel : (beta : ℝ) * Real.log z ≤ Real.log D) :
    (∑ T ∈ longFirstStoppedPrefixes upper (longBetaRosserCut D beta)
        (dimensionPrimeRange 2 z) r,
          ∏ p ∈ T, (ν p : ℝ) / (p : ℝ)) ≤
      poissonTerm
        (∑ p ∈ logPrimeTail z r
            (((beta - 1 : ℕ) : ℝ) / beta),
          (ν p : ℝ) / (p : ℝ)) r := by
  let a : ℝ := (((beta - 1 : ℕ) : ℝ) / beta)
  let F := longFirstStoppedPrefixes upper (longBetaRosserCut D beta)
    (dimensionPrimeRange 2 z) r
  let Q := logPrimeTail z r a
  have hFQ : F ⊆ Q.powersetCard r := by
    intro T hTF
    have hdata := mem_longFirstStoppedPrefixes.mp hTF
    rcases hdata.2.2 with ⟨hT, hstop, hpred⟩
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, hdata.2.1⟩
    simpa [Q, a, hdata.2.1] using longBetaFirstStop_subset_logPrimeTail upper
      hD hbeta hz hlevel hT hdata.1 hstop hpred
  have hg0 : ∀ p ∈ Q, 0 ≤ (ν p : ℝ) / (p : ℝ) := by
    intro p hp
    positivity
  change (∑ T ∈ F, ∏ p ∈ T, (ν p : ℝ) / (p : ℝ)) ≤ _
  change _ ≤ poissonTerm (∑ p ∈ Q, (ν p : ℝ) / (p : ℝ)) r
  calc
    (∑ T ∈ F, ∏ p ∈ T, (ν p : ℝ) / (p : ℝ)) ≤
        ∑ T ∈ Q.powersetCard r,
          ∏ p ∈ T, (ν p : ℝ) / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hFQ
      intro T hTQ _
      apply Finset.prod_nonneg
      intro p hp
      exact hg0 p ((Finset.mem_powersetCard.mp hTQ).1 hp)
    _ ≤ poissonTerm (∑ p ∈ Q, (ν p : ℝ) / (p : ℝ)) r :=
      sum_powersetCard_prod_le_poissonTerm Q
        (fun p ↦ (ν p : ℝ) / (p : ℝ)) hg0 r

/-- On each cardinality shell, normalization costs only the explicit
dimension-two Euler constant and the geometric least-prime factor. -/
theorem longBetaFirstStopNormalizedShellR_le_euler_mul
    (ν : ℕ → ℕ) {D beta z r : ℕ} (upper : Bool)
    (hD : 1 < D) (hbeta : 2 ≤ beta) (hz : 2 ≤ z)
    (hlevel : (beta : ℝ) * Real.log z ≤ Real.log D)
    (hνlt : ∀ p ∈ dimensionPrimeRange 2 z, ν p < p)
    (hνtwo : ∀ p ∈ dimensionPrimeRange 2 z, ν p ≤ 2) :
    longFirstStopNormalizedShellR upper (longBetaRosserCut D beta)
        (fun p ↦ (ν p : ℝ) / (p : ℝ))
        (dimensionPrimeRange 2 z) r ≤
      dimensionTwoEulerConstant *
          (((((beta - 1 : ℕ) : ℝ) / beta)⁻¹) ^ 2) ^ r *
        ∑ T ∈ longFirstStoppedPrefixes upper (longBetaRosserCut D beta)
            (dimensionPrimeRange 2 z) r,
          ∏ p ∈ T, (ν p : ℝ) / (p : ℝ) := by
  classical
  let P := dimensionPrimeRange 2 z
  let cut := longBetaRosserCut D beta
  let g : ℕ → ℝ := fun p ↦ (ν p : ℝ) / (p : ℝ)
  let A : ℝ := (((((beta - 1 : ℕ) : ℝ) / beta)⁻¹) ^ 2)
  let C := dimensionTwoEulerConstant
  let F := longFirstStoppedPrefixes upper cut P r
  have hright : C * A ^ r * ∑ T ∈ F, ∏ p ∈ T, g p =
      ∑ T ∈ P.powersetCard r,
        if IsLongFirstStopped upper cut T then
          C * A ^ r * ∏ p ∈ T, g p
        else 0 := by
    rw [Finset.mul_sum]
    change (∑ T ∈ F, C * A ^ r * ∏ p ∈ T, g p) = _
    change (∑ T ∈ (P.powersetCard r).filter
      (IsLongFirstStopped upper cut), C * A ^ r * ∏ p ∈ T, g p) = _
    exact Finset.sum_filter _ _
  change longFirstStopNormalizedShellR upper cut g P r ≤
    C * A ^ r * ∑ T ∈ F, ∏ p ∈ T, g p
  rw [hright]
  unfold longFirstStopNormalizedShellR
  apply Finset.sum_le_sum
  intro T hTCard
  have hTData := Finset.mem_powersetCard.mp hTCard
  have hTP : T ⊆ dimensionPrimeRange 2 z := by simpa [P] using hTData.1
  by_cases hT : T.Nonempty
  · by_cases hfirst :
      longRosserRho upper cut T = false ∧
        longPrefixAllowed
          (longRosserRho upper cut)
            (T.erase (T.min' hT)) = true
    · have hIs : IsLongFirstStopped upper cut T := by
        rw [isLongFirstStopped_iff upper cut hT]
        exact hfirst
      simp only [dif_pos hT, if_pos hfirst, if_pos hIs]
      have hstop :
          longRosserRho upper (longBetaRosserCut D beta) T = false := by
        simpa [cut] using hfirst.1
      have hpred : longPrefixAllowed
          (longRosserRho upper (longBetaRosserCut D beta))
            (T.erase (T.min' hT)) = true := by
        simpa [cut] using hfirst.2
      have hEuler := longBetaFirstStop_eulerFactor_le ν upper hD hbeta hz
        hlevel hνlt hνtwo hT hTP hstop hpred
      change (∏ p ∈ P.filter (fun p ↦ T.min' hT ≤ p),
        (1 - g p))⁻¹ ≤ C * A ^ T.card at hEuler
      have hprod0 : 0 ≤ ∏ p ∈ T, g p := by
        apply Finset.prod_nonneg
        intro p hp
        dsimp [g]
        positivity
      calc
        (∏ p ∈ T, g p) *
            (∏ p ∈ P.filter (fun p ↦ T.min' hT ≤ p),
              (1 - g p))⁻¹ ≤
            (∏ p ∈ T, g p) * (C * A ^ T.card) :=
          mul_le_mul_of_nonneg_left hEuler hprod0
        _ = C * A ^ r * ∏ p ∈ T, g p := by
          rw [hTData.2]
          ring
    · have hnotIs : ¬ IsLongFirstStopped upper cut T := by
        rw [isLongFirstStopped_iff upper cut hT]
        exact hfirst
      simp [hT, hfirst, hnotIs]
  · have hnotIs : ¬ IsLongFirstStopped upper cut T := by
      intro hIs
      exact hT hIs.choose
    simp [hT, hnotIs]

/-- The fixed endpoint allowance in the logarithmic prime-tail estimate. -/
noncomputable def longBetaLogTailConstant : ℝ :=
  2 * primeReciprocalErrorConstant + 1 / 2

theorem longBetaLogTailConstant_pos : 0 < longBetaLogTailConstant := by
  unfold longBetaLogTailConstant
  nlinarith [primeReciprocalErrorConstant_nonneg]

/-- Explicit geometric ratio controlling the normalized stopped-prefix
shells after the dimension-two Euler and Stirling estimates. -/
noncomputable def longBetaStopRatio (beta K : ℕ) : ℝ :=
  let a : ℝ := (((beta - 1 : ℕ) : ℝ) / beta)
  (a⁻¹ ^ 2) *
    (2 * Real.exp 1 *
      (-Real.log a + longBetaLogTailConstant / (K : ℝ)))

theorem longBetaStopRatio_nonneg {beta K : ℕ}
    (hbeta : 2 ≤ beta) (hK : 1 ≤ K) :
    0 ≤ longBetaStopRatio beta K := by
  let a : ℝ := (((beta - 1 : ℕ) : ℝ) / beta)
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos (by exact_mod_cast (show 0 < beta - 1 by omega))
      (by exact_mod_cast (show 0 < beta by omega))
  have ha1 : a ≤ 1 := by
    dsimp [a]
    rw [div_le_one (by exact_mod_cast (show 0 < beta by omega) :
      (0 : ℝ) < beta)]
    exact_mod_cast Nat.sub_le beta 1
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  unfold longBetaStopRatio
  dsimp only
  exact mul_nonneg (sq_nonneg _)
    (mul_nonneg (by positivity)
      (add_nonneg (neg_nonneg.mpr (Real.log_nonpos ha.le ha1))
        (div_nonneg longBetaLogTailConstant_pos.le hKpos.le)))

/-- Along the explicit diagonal `beta=n+2`, `K=n+1`, the stopped-prefix
geometric ratio tends to zero.  Thus the numerical small-ratio condition in
the finite beta theorem is unconditional and eventually holds. -/
theorem tendsto_longBetaStopRatio_diagonal :
    Tendsto (fun n : ℕ ↦ longBetaStopRatio (n + 2) (n + 1))
      atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) / (n + 2 : ℕ)
  have hu : Tendsto u atTop (𝓝 1) := by
    have h := tendsto_add_mul_div_add_mul_atTop_nhds
      (𝕜 := ℝ) 1 2 1 (d := 1) one_ne_zero
    simpa [u, Nat.cast_add, Nat.cast_one, add_comm, add_left_comm,
      add_assoc] using h
  have huInvSq : Tendsto (fun n ↦ (u n)⁻¹ ^ 2) atTop (𝓝 1) := by
    simpa using (hu.inv₀ one_ne_zero).pow 2
  have huLog : Tendsto (fun n ↦ -Real.log (u n)) atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hu
    simpa using hlog.neg
  have htail : Tendsto
      (fun n : ℕ ↦ longBetaLogTailConstant / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hinner : Tendsto (fun n ↦
      2 * Real.exp 1 *
        (-Real.log (u n) +
          longBetaLogTailConstant / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa using (huLog.add htail).const_mul (2 * Real.exp 1)
  have hprod := huInvSq.mul hinner
  simpa [longBetaStopRatio, u, Nat.cast_add, Nat.cast_one] using hprod

/-- Every shell at or above `K` is bounded by the `r`-th power of the
explicit stopped-prefix ratio. -/
theorem longBetaFirstStopNormalizedShellR_le_geometric
    (ν : ℕ → ℕ) {D beta z K r : ℕ} (upper : Bool)
    (hD : 1 < D) (hbeta : 2 ≤ beta) (hz : 2 ≤ z)
    (hlevel : (beta : ℝ) * Real.log z ≤ Real.log D)
    (hνlt : ∀ p ∈ dimensionPrimeRange 2 z, ν p < p)
    (hνtwo : ∀ p ∈ dimensionPrimeRange 2 z, ν p ≤ 2)
    (hK : 1 ≤ K) (hKr : K ≤ r) :
    longFirstStopNormalizedShellR upper (longBetaRosserCut D beta)
        (fun p ↦ (ν p : ℝ) / (p : ℝ))
        (dimensionPrimeRange 2 z) r ≤
      dimensionTwoEulerConstant * (longBetaStopRatio beta K) ^ r := by
  let a : ℝ := (((beta - 1 : ℕ) : ℝ) / beta)
  let A : ℝ := a⁻¹ ^ 2
  let B : ℝ := longBetaLogTailConstant
  let L : ℝ := -Real.log a
  let c : ℝ := L + B / (K : ℝ)
  let b : ℝ := 2 * Real.exp 1 * c
  let q : ℝ := A * b
  let Q := logPrimeTail z r a
  let S : ℝ := ∑ p ∈ Q, (ν p : ℝ) / (p : ℝ)
  let F := longFirstStoppedPrefixes upper (longBetaRosserCut D beta)
    (dimensionPrimeRange 2 z) r
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos (by exact_mod_cast (show 0 < beta - 1 by omega))
      (by exact_mod_cast (show 0 < beta by omega))
  have ha1 : a ≤ 1 := by
    dsimp [a]
    rw [div_le_one (by exact_mod_cast (show 0 < beta by omega) :
      (0 : ℝ) < beta)]
    exact_mod_cast Nat.sub_le beta 1
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact neg_nonneg.mpr (Real.log_nonpos ha.le ha1)
  have hB0 : 0 ≤ B := longBetaLogTailConstant_pos.le
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    exact add_nonneg hL0 (div_nonneg hB0 hKpos.le)
  have hb0 : 0 ≤ b := by
    dsimp [b]
    positivity
  have hA0 : 0 ≤ A := by
    dsimp [A]
    positivity
  have hS0 : 0 ≤ S := by
    dsimp [S, Q]
    apply Finset.sum_nonneg
    intro p hp
    positivity
  have hSBound0 := sum_nu_div_logPrimeTail_le ν
    (z := z) (r := r) (a := a) hz ha ha1 hνtwo
  have hSBound : S ≤ 2 * ((r : ℝ) * L + B) := by
    calc
      S ≤ 2 * (-(r : ℝ) * Real.log a +
          2 * primeReciprocalErrorConstant + 1 / 2) := by
        simpa [S, Q] using hSBound0
      _ = 2 * ((r : ℝ) * L + B) := by
        dsimp [L, B, longBetaLogTailConstant]
        ring
  have hBdiv : B / (r : ℝ) ≤ B / (K : ℝ) :=
    div_le_div_of_nonneg_left hB0 hKpos
      (by exact_mod_cast hKr)
  have hSdiv : S / (r : ℝ) ≤ 2 * c := by
    calc
      S / (r : ℝ) ≤ (2 * ((r : ℝ) * L + B)) / (r : ℝ) :=
        div_le_div_of_nonneg_right hSBound hrpos.le
      _ = 2 * (L + B / (r : ℝ)) := by field_simp
      _ ≤ 2 * (L + B / (K : ℝ)) := by nlinarith
      _ = 2 * c := by rfl
  have hbase : Real.exp 1 * S / (r : ℝ) ≤ b := by
    dsimp [b]
    calc
      Real.exp 1 * S / (r : ℝ) = Real.exp 1 * (S / (r : ℝ)) := by ring
      _ ≤ Real.exp 1 * (2 * c) :=
        mul_le_mul_of_nonneg_left hSdiv (Real.exp_pos 1).le
      _ = 2 * Real.exp 1 * c := by ring
  have hmassPoisson := longBetaFirstStopped_prod_le_poissonTerm ν
    (r := r) upper hD hbeta hz hlevel
  have hmass : (∑ T ∈ F, ∏ p ∈ T, (ν p : ℝ) / (p : ℝ)) ≤ b ^ r := by
    have hstirling := poissonTerm_le_stirling hS0 (show 1 ≤ r by omega)
    change (∑ T ∈ F, ∏ p ∈ T, (ν p : ℝ) / (p : ℝ)) ≤ _ at hmassPoisson
    change poissonTerm S r ≤ (Real.exp 1 * S / (r : ℝ)) ^ r at hstirling
    exact hmassPoisson.trans <| hstirling.trans <|
      pow_le_pow_left₀ (by positivity) hbase r
  have hshell := longBetaFirstStopNormalizedShellR_le_euler_mul ν
    (r := r) upper hD hbeta hz hlevel hνlt hνtwo
  change longFirstStopNormalizedShellR upper (longBetaRosserCut D beta)
      (fun p ↦ (ν p : ℝ) / (p : ℝ)) (dimensionPrimeRange 2 z) r ≤
    dimensionTwoEulerConstant * A ^ r *
      ∑ T ∈ F, ∏ p ∈ T, (ν p : ℝ) / (p : ℝ) at hshell
  calc
    longFirstStopNormalizedShellR upper (longBetaRosserCut D beta)
        (fun p ↦ (ν p : ℝ) / (p : ℝ))
        (dimensionPrimeRange 2 z) r ≤
        dimensionTwoEulerConstant * A ^ r *
          ∑ T ∈ F, ∏ p ∈ T, (ν p : ℝ) / (p : ℝ) := hshell
    _ ≤ dimensionTwoEulerConstant * A ^ r * b ^ r := by
      exact mul_le_mul_of_nonneg_left hmass
        (mul_nonneg dimensionTwoEulerConstant_pos.le (pow_nonneg hA0 r))
    _ = dimensionTwoEulerConstant * q ^ r := by
      change dimensionTwoEulerConstant * A ^ r * b ^ r =
        dimensionTwoEulerConstant * (A * b) ^ r
      calc
        dimensionTwoEulerConstant * A ^ r * b ^ r =
            dimensionTwoEulerConstant * (A ^ r * b ^ r) := by ring
        _ = dimensionTwoEulerConstant * (A * b) ^ r :=
          congrArg (dimensionTwoEulerConstant * ·) (mul_pow A b r).symm
    _ = dimensionTwoEulerConstant * (longBetaStopRatio beta K) ^ r := by
      rfl

/-- Summing all first-stop shells gives an explicit geometric tail once the
ratio is at most one half.  This is the finite normalized fundamental-lemma
estimate underlying the concrete beta certificate. -/
theorem longBetaFirstStopNormalizedR_le_geometric
    (ν : ℕ → ℕ) {D beta z K : ℕ} (upper : Bool)
    (hD : 1 < D) (hbeta : 2 ≤ beta) (hz : 2 ≤ z)
    (hlogLevel : (beta : ℝ) * Real.log z ≤ Real.log D)
    (hpowLevel : z ^ (K + beta) < D)
    (hνlt : ∀ p ∈ dimensionPrimeRange 2 z, ν p < p)
    (hνtwo : ∀ p ∈ dimensionPrimeRange 2 z, ν p ≤ 2)
    (hK : 1 ≤ K)
    (hratio : 2 * longBetaStopRatio beta K ≤ 1) :
    longFirstStopNormalizedR upper (longBetaRosserCut D beta)
        (fun p ↦ (ν p : ℝ) / (p : ℝ))
        (dimensionPrimeRange 2 z) ≤
      2 * dimensionTwoEulerConstant *
        (longBetaStopRatio beta K) ^ K := by
  let P := dimensionPrimeRange 2 z
  let q := longBetaStopRatio beta K
  have hq0 : 0 ≤ q := longBetaStopRatio_nonneg hbeta hK
  have hqhalf : q ≤ 1 / 2 := by linarith
  have hq1 : q < 1 := hqhalf.trans_lt (by norm_num)
  rw [longFirstStopNormalizedR_eq_sum_shells]
  calc
    (∑ r ∈ Finset.range (P.card + 1),
        longFirstStopNormalizedShellR upper (longBetaRosserCut D beta)
          (fun p ↦ (ν p : ℝ) / (p : ℝ)) P r) ≤
        ∑ r ∈ Finset.range (P.card + 1),
          if K ≤ r then dimensionTwoEulerConstant * q ^ r else 0 := by
      apply Finset.sum_le_sum
      intro r hrange
      by_cases hKr : K ≤ r
      · rw [if_pos hKr]
        exact longBetaFirstStopNormalizedShellR_le_geometric ν upper
          hD hbeta hz hlogLevel hνlt hνtwo hK hKr
      · rw [if_neg hKr,
          longBetaFirstStopNormalizedShellR_eq_zero_of_lt ν upper hz
            hpowLevel (by omega)]
    _ = ∑ r ∈ Finset.Ico K (P.card + 1),
          dimensionTwoEulerConstant * q ^ r := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      · intro r hr
        rfl
    _ = dimensionTwoEulerConstant *
        ∑ r ∈ Finset.Ico K (P.card + 1), q ^ r := by
      rw [Finset.mul_sum]
    _ ≤ dimensionTwoEulerConstant * (q ^ K / (1 - q)) := by
      apply mul_le_mul_of_nonneg_left _ dimensionTwoEulerConstant_pos.le
      exact geom_sum_Ico_le_of_lt_one hq0 hq1
    _ ≤ 2 * dimensionTwoEulerConstant * q ^ K := by
      have hden : 0 < 1 - q := sub_pos.mpr hq1
      have hpow0 : 0 ≤ q ^ K := pow_nonneg hq0 K
      calc
        dimensionTwoEulerConstant * (q ^ K / (1 - q)) ≤
            dimensionTwoEulerConstant * (2 * q ^ K) := by
          apply mul_le_mul_of_nonneg_left _ dimensionTwoEulerConstant_pos.le
          rw [div_le_iff₀ hden]
          nlinarith [mul_nonneg hpow0 (sub_nonneg.mpr hqhalf)]
        _ = 2 * dimensionTwoEulerConstant * q ^ K := by ring

private theorem product_one_sub_eq_mobius_sum
    (g : ℕ → ℝ) (P : Finset ℕ) :
    (∏ p ∈ P, (1 - g p)) =
      ∑ T ∈ P.powerset,
        (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p := by
  have hexpand := Finset.prod_one_add (s := P) (f := fun p ↦ -g p)
  calc
    (∏ p ∈ P, (1 - g p)) = ∏ p ∈ P, (1 + -g p) := by
      apply Finset.prod_congr rfl
      intro p hp
      ring
    _ = ∑ T ∈ P.powerset, ∏ p ∈ T, -g p := hexpand
    _ = ∑ T ∈ P.powerset,
        (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      ring

/-- A generic cardinality-tail bound for stopped-prefix mass.  This deliberately
keeps the exact Rosser cancellation in the identity above; the factor `2` only
enters when the remaining high-cardinality coefficients are bounded termwise. -/
theorem longRosserStopMassR_le_two_mul_elementaryTail
    (upper : Bool) (cut : Finset ℕ → Bool) {g : ℕ → ℝ}
    {P : Finset ℕ} {K : ℕ}
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hg1 : ∀ p ∈ P, g p ≤ 1)
    (hexact : ∀ T, T ⊆ P → T.card < K →
      longRosserWeight upper cut T = (-1 : ℚ) ^ T.card) :
    longRosserStopMassR upper cut g P ≤
      2 * elementaryTail P g K := by
  have hmass0 := longRosserStopMassR_nonneg upper cut hg0 hg1
  have hmassAbs :
      longRosserStopMassR upper cut g P =
        |longRosserWeightedDensityR upper cut g P -
          ∏ p ∈ P, (1 - g p)| := by
    cases upper with
    | false =>
        have hid := product_sub_longRosserWeightedDensityR_lower cut g P
        rw [← hid, abs_sub_comm, abs_of_nonneg]
        exact hid.symm ▸ hmass0
    | true =>
        have hid := longRosserWeightedDensityR_upper_sub_product cut g P
        rw [hid, abs_of_nonneg hmass0]
  rw [hmassAbs, longRosserWeightedDensityR,
    product_one_sub_eq_mobius_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ T ∈ P.powerset,
        ((longRosserWeight upper cut T : ℝ) * ∏ p ∈ T, g p -
          (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p)| ≤
        ∑ T ∈ P.powerset,
          |(longRosserWeight upper cut T : ℝ) * ∏ p ∈ T, g p -
            (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ P.powerset,
        if K ≤ T.card then 2 * ∏ p ∈ T, g p else 0 := by
      apply Finset.sum_le_sum
      intro T hTPower
      have hTP : T ⊆ P := Finset.mem_powerset.mp hTPower
      have hprod0 : 0 ≤ ∏ p ∈ T, g p := by
        apply Finset.prod_nonneg
        intro p hp
        exact hg0 p (hTP hp)
      by_cases hcard : K ≤ T.card
      · rw [if_pos hcard]
        have hwabsQ := longRosserWeight_unit upper cut P T hTPower
        have hwabsR : |(longRosserWeight upper cut T : ℝ)| ≤ 1 := by
          exact_mod_cast hwabsQ
        calc
          |(longRosserWeight upper cut T : ℝ) * ∏ p ∈ T, g p -
              (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p| =
              |(longRosserWeight upper cut T : ℝ) -
                (-1 : ℝ) ^ T.card| * ∏ p ∈ T, g p := by
            rw [← sub_mul, abs_mul, abs_of_nonneg hprod0]
          _ ≤ 2 * ∏ p ∈ T, g p := by
            apply mul_le_mul_of_nonneg_right _ hprod0
            calc
              |(longRosserWeight upper cut T : ℝ) -
                  (-1 : ℝ) ^ T.card| ≤
              |(longRosserWeight upper cut T : ℝ)| +
                    |(-1 : ℝ) ^ T.card| := abs_sub _ _
              _ ≤ 2 := by
                rw [abs_pow, abs_neg, abs_one, one_pow]
                linarith
      · rw [if_neg hcard]
        have heqQ := hexact T hTP (by omega)
        have heqR : (longRosserWeight upper cut T : ℝ) =
            (-1 : ℝ) ^ T.card := by
          exact_mod_cast heqQ
        rw [heqR]
        simp
    _ = 2 * elementaryTail P g K := by
      rw [elementaryTail, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      by_cases hcard : K ≤ T.card <;> simp [hcard]

/-- Explicit Poisson/Stirling consequence for the concrete beta cutoff.  It is
a useful finite sanity bound; the sharper paper-range estimate below refines
this by summing stopped chains rather than all high-cardinality supports. -/
theorem longBetaRosserStopMassR_le_stirling
    {D beta z K : ℕ} {P : Finset ℕ} {g : ℕ → ℝ}
    (hz : 1 ≤ z) (hPz : ∀ p ∈ P, p ≤ z)
    (hlevel : z ^ (K + beta) < D)
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hg1 : ∀ p ∈ P, g p ≤ 1)
    (hK : 1 ≤ K)
    (hhalf : 2 * (∑ p ∈ P, g p) ≤ K + 1)
    (upper : Bool) :
    longRosserStopMassR upper (longBetaRosserCut D beta) g P ≤
      4 * (Real.exp 1 * (∑ p ∈ P, g p) / K) ^ K := by
  calc
    longRosserStopMassR upper (longBetaRosserCut D beta) g P ≤
        2 * elementaryTail P g K :=
      longRosserStopMassR_le_two_mul_elementaryTail upper
        (longBetaRosserCut D beta) hg0 hg1
        (fun T hTP hcard ↦
          longBetaRosserWeight_eq_exact_of_card_lt hz hPz hlevel
            hTP hcard upper)
    _ ≤ 2 * (2 * (Real.exp 1 * (∑ p ∈ P, g p) / K) ^ K) := by
      gcongr
      exact elementaryTail_le_two_mul_stirling P g hg0 hK hhalf
    _ = 4 * (Real.exp 1 * (∑ p ∈ P, g p) / K) ^ K := by ring

/-- The real local probability attached to a forbidden residue system. -/
noncomputable def longLocalDensityR (Ω : ℕ → Finset ℕ) (p : ℕ) : ℝ :=
  (Ω p).card / (p : ℝ)

/-- The exact `[w,z)` prime-mass estimate used in the stopped-chain
calculation, specialized to residue multiplicities. -/
theorem sum_longLocalDensityR_dimensionPrimeRange_le
    (Ω : ℕ → Finset ℕ) {w z : ℕ}
    (hw : 2 ≤ w) (hwz : w ≤ z)
    (htwo : ∀ p ∈ dimensionPrimeRange w z, (Ω p).card ≤ 2) :
    (∑ p ∈ dimensionPrimeRange w z, longLocalDensityR Ω p) ≤
      2 * (Real.log (Real.log (z : ℝ)) -
        Real.log (Real.log (w : ℝ)) +
        2 * primeReciprocalErrorConstant + 1 / 2) := by
  simpa only [longLocalDensityR] using
    sum_nu_div_prime_le_loglog (fun p ↦ (Ω p).card) hw hwz htwo

private theorem cast_longWeightedDensityQ_rosser
    (upper : Bool) (cut : Finset ℕ → Bool)
    (P : Finset ℕ) (Ω : ℕ → Finset ℕ) :
    (longWeightedDensityQ (longRosserWeight upper cut) P Ω : ℝ) =
      longRosserWeightedDensityR upper cut (longLocalDensityR Ω) P := by
  unfold longWeightedDensityQ longRosserWeightedDensityR longLocalDensityR
  push_cast
  apply Finset.sum_congr rfl
  intro T hT
  simp only [longSieveNu, longSieveModulus, Nat.cast_prod]
  rw [Finset.prod_div_distrib]
  ring

private theorem cast_longSieveDensityQ_eq_product
    (P : Finset ℕ) (Ω : ℕ → Finset ℕ) :
    (longSieveDensityQ P Ω : ℝ) =
      ∏ p ∈ P, (1 - longLocalDensityR Ω p) := by
  unfold longSieveDensityQ longLocalDensityR
  push_cast
  rfl

/-- Exact upper local-density error for the concrete beta weight. -/
theorem cast_longBetaRosserWeightedDensity_upper_sub
    (D beta : ℕ) (P : Finset ℕ) (Ω : ℕ → Finset ℕ) :
    (longWeightedDensityQ
        (longRosserWeight true (longBetaRosserCut D beta)) P Ω : ℝ) -
        (longSieveDensityQ P Ω : ℝ) =
      longRosserStopMassR true (longBetaRosserCut D beta)
        (longLocalDensityR Ω) P := by
  rw [cast_longWeightedDensityQ_rosser,
    cast_longSieveDensityQ_eq_product]
  exact longRosserWeightedDensityR_upper_sub_product _ _ _

/-- Exact lower local-density error for the concrete beta weight. -/
theorem cast_longSieveDensity_sub_longBetaRosserWeightedDensity_lower
    (D beta : ℕ) (P : Finset ℕ) (Ω : ℕ → Finset ℕ) :
    (longSieveDensityQ P Ω : ℝ) -
        (longWeightedDensityQ
          (longRosserWeight false (longBetaRosserCut D beta)) P Ω : ℝ) =
      longRosserStopMassR false (longBetaRosserCut D beta)
        (longLocalDensityR Ω) P := by
  rw [cast_longWeightedDensityQ_rosser,
    cast_longSieveDensityQ_eq_product]
  exact product_sub_longRosserWeightedDensityR_lower _ _ _

/-! ### Finite certificate interface for the beta fundamental lemma -/

/-- All finite properties of a pair of beta-sieve weights needed by the
long-interval consequence.  This is a certificate type, not an axiom: a later
Rosser construction must produce a term of this structure. -/
structure LongBetaWeightCertificate (D : ℕ) (P : Finset ℕ)
    (Ω : ℕ → Finset ℕ) (δ : ℚ) where
  /-- The lower-bound squarefree sieve weight. -/
  lowerWeight : Finset ℕ → ℚ
  /-- The upper-bound squarefree sieve weight. -/
  upperWeight : Finset ℕ → ℚ
  lowerSieve : IsLongLowerSieveWeight P lowerWeight
  upperSieve : IsLongUpperSieveWeight P upperWeight
  lowerUnit : IsLongUnitBounded P lowerWeight
  upperUnit : IsLongUnitBounded P upperWeight
  lowerSupport : IsLongLevelSupported D P lowerWeight
  upperSupport : IsLongLevelSupported D P upperWeight
  lowerMain :
    |longWeightedDensityQ lowerWeight P Ω - longSieveDensityQ P Ω| ≤
      δ * longSieveDensityQ P Ω
  upperMain :
    |longWeightedDensityQ upperWeight P Ω - longSieveDensityQ P Ω| ≤
      δ * longSieveDensityQ P Ω

/-- The exact rational relative error of the concrete lower/upper Rosser pair.
Using a sum rather than a maximum keeps the certificate proof algebraic. -/
noncomputable def longBetaRosserRelativeErrorQ
    (D beta : ℕ) (P : Finset ℕ) (Ω : ℕ → Finset ℕ) : ℚ :=
  (|longWeightedDensityQ
        (longRosserWeight false (longBetaRosserCut D beta)) P Ω -
      longSieveDensityQ P Ω| +
    |longWeightedDensityQ
        (longRosserWeight true (longBetaRosserCut D beta)) P Ω -
      longSieveDensityQ P Ω|) /
    longSieveDensityQ P Ω

theorem longSieveDensityQ_pos_of_lt
    {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime)
    (hνlt : ∀ p ∈ P, (Ω p).card < p) :
    0 < longSieveDensityQ P Ω := by
  unfold longSieveDensityQ
  apply Finset.prod_pos
  intro p hp
  have hpQ : (0 : ℚ) < p := by exact_mod_cast (hprime p hp).pos
  rw [sub_pos, div_lt_one hpQ]
  exact_mod_cast hνlt p hp

theorem longBetaRosserRelativeErrorQ_nonneg
    {D beta : ℕ} {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime)
    (hνlt : ∀ p ∈ P, (Ω p).card < p) :
    0 ≤ longBetaRosserRelativeErrorQ D beta P Ω := by
  unfold longBetaRosserRelativeErrorQ
  exact div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (longSieveDensityQ_pos_of_lt hprime hνlt).le

/-- After casting to the reals, the exact rational error of the concrete
Rosser pair is the sum of the two normalized first-stop masses. -/
theorem cast_longBetaRosserRelativeErrorQ_eq_normalized
    {D beta : ℕ} {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime)
    (hνlt : ∀ p ∈ P, (Ω p).card < p) :
    (longBetaRosserRelativeErrorQ D beta P Ω : ℝ) =
      longFirstStopNormalizedR false (longBetaRosserCut D beta)
          (longLocalDensityR Ω) P +
        longFirstStopNormalizedR true (longBetaRosserCut D beta)
          (longLocalDensityR Ω) P := by
  have hg0 : ∀ p ∈ P, 0 ≤ longLocalDensityR Ω p := by
    intro p hp
    unfold longLocalDensityR
    positivity
  have hg1 : ∀ p ∈ P, longLocalDensityR Ω p < 1 := by
    intro p hp
    unfold longLocalDensityR
    rw [div_lt_one (by exact_mod_cast (hprime p hp).pos : (0 : ℝ) < p)]
    exact_mod_cast hνlt p hp
  have hl0 := longRosserStopMassR_nonneg false
    (longBetaRosserCut D beta) hg0 (fun p hp ↦ (hg1 p hp).le)
  have hu0 := longRosserStopMassR_nonneg true
    (longBetaRosserCut D beta) hg0 (fun p hp ↦ (hg1 p hp).le)
  have hlid := cast_longSieveDensity_sub_longBetaRosserWeightedDensity_lower
    D beta P Ω
  have huid := cast_longBetaRosserWeightedDensity_upper_sub D beta P Ω
  have hlabs :
      |(longWeightedDensityQ
          (longRosserWeight false (longBetaRosserCut D beta)) P Ω : ℝ) -
        (longSieveDensityQ P Ω : ℝ)| =
        longRosserStopMassR false (longBetaRosserCut D beta)
          (longLocalDensityR Ω) P := by
    rw [abs_sub_comm, abs_of_nonneg]
    · exact hlid
    · rw [hlid]
      exact hl0
  have huabs :
      |(longWeightedDensityQ
          (longRosserWeight true (longBetaRosserCut D beta)) P Ω : ℝ) -
        (longSieveDensityQ P Ω : ℝ)| =
        longRosserStopMassR true (longBetaRosserCut D beta)
          (longLocalDensityR Ω) P := by
    rw [abs_of_nonneg]
    · exact huid
    · rw [huid]
      exact hu0
  unfold longBetaRosserRelativeErrorQ
  push_cast
  rw [hlabs, huabs, cast_longSieveDensityQ_eq_product, add_div,
    longRosserStopMassR_div_product_eq_normalized false
      (longBetaRosserCut D beta) hg1,
    longRosserStopMassR_div_product_eq_normalized true
      (longBetaRosserCut D beta) hg1]

/-- Concrete geometric bound for the exact rational relative error of the
constructed lower/upper beta-weight pair on the prime interval `[2,z)`. -/
theorem cast_longBetaRosserRelativeErrorQ_le_geometric
    (Ω : ℕ → Finset ℕ) {D beta z K : ℕ}
    (hD : 1 < D) (hbeta : 2 ≤ beta) (hz : 2 ≤ z)
    (hlogLevel : (beta : ℝ) * Real.log z ≤ Real.log D)
    (hpowLevel : z ^ (K + beta) < D)
    (hνlt : ∀ p ∈ dimensionPrimeRange 2 z, (Ω p).card < p)
    (hνtwo : ∀ p ∈ dimensionPrimeRange 2 z, (Ω p).card ≤ 2)
    (hK : 1 ≤ K)
    (hratio : 2 * longBetaStopRatio beta K ≤ 1) :
    (longBetaRosserRelativeErrorQ D beta
        (dimensionPrimeRange 2 z) Ω : ℝ) ≤
      4 * dimensionTwoEulerConstant *
        (longBetaStopRatio beta K) ^ K := by
  have hprime : ∀ p ∈ dimensionPrimeRange 2 z, p.Prime := by
    intro p hp
    exact (mem_dimensionPrimeRange.mp hp).1
  rw [cast_longBetaRosserRelativeErrorQ_eq_normalized hprime hνlt]
  have hl := longBetaFirstStopNormalizedR_le_geometric
    (fun p ↦ (Ω p).card) false hD hbeta hz hlogLevel hpowLevel
      hνlt hνtwo hK hratio
  have hu := longBetaFirstStopNormalizedR_le_geometric
    (fun p ↦ (Ω p).card) true hD hbeta hz hlogLevel hpowLevel
      hνlt hνtwo hK hratio
  change longFirstStopNormalizedR false (longBetaRosserCut D beta)
      (longLocalDensityR Ω) (dimensionPrimeRange 2 z) +
    longFirstStopNormalizedR true (longBetaRosserCut D beta)
      (longLocalDensityR Ω) (dimensionPrimeRange 2 z) ≤ _
  have hl' : longFirstStopNormalizedR false (longBetaRosserCut D beta)
      (longLocalDensityR Ω) (dimensionPrimeRange 2 z) ≤
      2 * dimensionTwoEulerConstant *
        (longBetaStopRatio beta K) ^ K := by
    change longFirstStopNormalizedR false (longBetaRosserCut D beta)
      (fun p ↦ ((Ω p).card : ℝ) / (p : ℝ))
        (dimensionPrimeRange 2 z) ≤ _
    exact hl
  have hu' : longFirstStopNormalizedR true (longBetaRosserCut D beta)
      (longLocalDensityR Ω) (dimensionPrimeRange 2 z) ≤
      2 * dimensionTwoEulerConstant *
        (longBetaStopRatio beta K) ^ K := by
    change longFirstStopNormalizedR true (longBetaRosserCut D beta)
      (fun p ↦ ((Ω p).card : ℝ) / (p : ℝ))
        (dimensionPrimeRange 2 z) ≤ _
    exact hu
  calc
    longFirstStopNormalizedR false (longBetaRosserCut D beta)
        (longLocalDensityR Ω) (dimensionPrimeRange 2 z) +
      longFirstStopNormalizedR true (longBetaRosserCut D beta)
        (longLocalDensityR Ω) (dimensionPrimeRange 2 z) ≤
      2 * dimensionTwoEulerConstant * (longBetaStopRatio beta K) ^ K +
        2 * dimensionTwoEulerConstant * (longBetaStopRatio beta K) ^ K :=
      add_le_add hl' hu'
    _ = 4 * dimensionTwoEulerConstant *
        (longBetaStopRatio beta K) ^ K := by ring

/-- Fully constructed finite beta-weight certificate.  No fundamental lemma
is assumed here: its error field is the exact rational relative error of the
kernel-checked Rosser weights.  Subsequent analytic estimates can bound this
quantity without changing the interval-sieve API. -/
noncomputable def concreteLongBetaWeightCertificate
    {D beta : ℕ} {P : Finset ℕ} (Ω : ℕ → Finset ℕ)
    (hD : 1 < D) (hbeta : 1 ≤ beta)
    (hprime : ∀ p ∈ P, p.Prime) (hsmall : ∀ p ∈ P, p < D)
    (hνlt : ∀ p ∈ P, (Ω p).card < p) :
    LongBetaWeightCertificate D P Ω
      (longBetaRosserRelativeErrorQ D beta P Ω) where
  lowerWeight := longRosserWeight false (longBetaRosserCut D beta)
  upperWeight := longRosserWeight true (longBetaRosserCut D beta)
  lowerSieve := (longRosserWeight_sieves P _).1
  upperSieve := (longRosserWeight_sieves P _).2
  lowerUnit := longRosserWeight_unit false _ P
  upperUnit := longRosserWeight_unit true _ P
  lowerSupport := longBetaRosserWeight_levelSupported hD hbeta hprime hsmall false
  upperSupport := longBetaRosserWeight_levelSupported hD hbeta hprime hsmall true
  lowerMain := by
    let A := |longWeightedDensityQ
      (longRosserWeight false (longBetaRosserCut D beta)) P Ω -
        longSieveDensityQ P Ω|
    let B := |longWeightedDensityQ
      (longRosserWeight true (longBetaRosserCut D beta)) P Ω -
        longSieveDensityQ P Ω|
    have hV := longSieveDensityQ_pos_of_lt hprime hνlt
    have hAB : A ≤ A + B := le_add_of_nonneg_right (abs_nonneg _)
    change A ≤ longBetaRosserRelativeErrorQ D beta P Ω *
      longSieveDensityQ P Ω
    rw [longBetaRosserRelativeErrorQ, div_mul_cancel₀ _ hV.ne']
    exact hAB
  upperMain := by
    let A := |longWeightedDensityQ
      (longRosserWeight false (longBetaRosserCut D beta)) P Ω -
        longSieveDensityQ P Ω|
    let B := |longWeightedDensityQ
      (longRosserWeight true (longBetaRosserCut D beta)) P Ω -
        longSieveDensityQ P Ω|
    have hV := longSieveDensityQ_pos_of_lt hprime hνlt
    have hAB : B ≤ A + B := le_add_of_nonneg_left (abs_nonneg _)
    change B ≤ longBetaRosserRelativeErrorQ D beta P Ω *
      longSieveDensityQ P Ω
    rw [longBetaRosserRelativeErrorQ, div_mul_cancel₀ _ hV.ne']
    exact hAB

/-- Full finite inclusion--exclusion, used for bounded sifting ranges and as a
normalization check for the certificate interface. -/
def longExactWeight (T : Finset ℕ) : ℚ :=
  (-1 : ℚ) ^ T.card

theorem longExactWeight_sieve (P : Finset ℕ) :
    IsLongLowerSieveWeight P longExactWeight ∧
      IsLongUpperSieveWeight P longExactWeight := by
  have hexact (B : Finset ℕ) :
      ∑ T ∈ B.powerset, longExactWeight T =
        if B = ∅ then 1 else 0 := by
    simp only [longExactWeight]
    exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x := B))
  constructor
  · intro B hBP
    exact le_of_eq (hexact B)
  · intro B hBP
    exact le_of_eq (hexact B).symm

theorem longExactWeight_unit (P : Finset ℕ) :
    IsLongUnitBounded P longExactWeight := by
  intro T hT
  simp [longExactWeight]

theorem longSieveModulus_mono {T P : Finset ℕ} (hTP : T ⊆ P)
    (hprime : ∀ p ∈ P, p.Prime) :
    longSieveModulus T ≤ longSieveModulus P := by
  simp only [longSieveModulus]
  exact Finset.prod_le_prod_of_subset_of_one_le hTP
    (fun p hpT ↦ by positivity)
    (fun p hpP hpT ↦ (hprime p hpP).one_le)

theorem longExactWeight_levelSupported {D : ℕ} {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hPD : longSieveModulus P ≤ D) :
    IsLongLevelSupported D P longExactWeight := by
  intro T hT hDT
  have hTP := Finset.mem_powerset.mp hT
  have := longSieveModulus_mono hTP hprime
  omega

/-- Expanding the local Euler product is exactly the weighted density of the
full inclusion--exclusion weights. -/
theorem longExactWeight_density (P : Finset ℕ) (Ω : ℕ → Finset ℕ) :
    longWeightedDensityQ longExactWeight P Ω =
      longSieveDensityQ P Ω := by
  have hexpand := Finset.prod_one_add
    (s := P) (f := fun p ↦ -(((Ω p).card : ℚ) / p))
  calc
    longWeightedDensityQ longExactWeight P Ω =
        ∑ T ∈ P.powerset,
          ∏ x ∈ T, -(((Ω x).card : ℚ) / (x : ℚ)) := by
      simp only [longWeightedDensityQ]
      apply Finset.sum_congr rfl
      intro T hT
      simp only [longExactWeight, longSieveNu, longSieveModulus,
        Nat.cast_prod]
      calc
        ((-1 : ℚ) ^ T.card * ∏ x ∈ T, ((Ω x).card : ℚ)) /
            ∏ x ∈ T, (x : ℚ) =
          ((∏ _x ∈ T, (-1 : ℚ)) *
            ∏ x ∈ T, ((Ω x).card : ℚ)) /
              ∏ x ∈ T, (x : ℚ) := by simp
        _ = (∏ x ∈ T, ((-1 : ℚ) * (Ω x).card)) /
              ∏ x ∈ T, (x : ℚ) := by
          rw [Finset.prod_mul_distrib]
        _ = ∏ x ∈ T,
              (((-1 : ℚ) * (Ω x).card) / (x : ℚ)) := by
          rw [Finset.prod_div_distrib]
        _ = ∏ x ∈ T, -(((Ω x).card : ℚ) / (x : ℚ)) := by
          apply Finset.prod_congr rfl
          intro p hp
          ring
    _ = ∏ p ∈ P, (1 + -(((Ω p).card : ℚ) / (p : ℚ))) :=
      hexpand.symm
    _ = longSieveDensityQ P Ω := by
      simp only [longSieveDensityQ]
      apply Finset.prod_congr rfl
      intro p hp
      ring

/-- For a support level containing the full product, exact inclusion--exclusion
is a beta-weight certificate with zero relative error. -/
def exactLongBetaWeightCertificate {D : ℕ} {P : Finset ℕ}
    (Ω : ℕ → Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hPD : longSieveModulus P ≤ D) :
    LongBetaWeightCertificate D P Ω 0 where
  lowerWeight := longExactWeight
  upperWeight := longExactWeight
  lowerSieve := (longExactWeight_sieve P).1
  upperSieve := (longExactWeight_sieve P).2
  lowerUnit := longExactWeight_unit P
  upperUnit := longExactWeight_unit P
  lowerSupport := longExactWeight_levelSupported hprime hPD
  upperSupport := longExactWeight_levelSupported hprime hPD
  lowerMain := by simp [longExactWeight_density]
  upperMain := by simp [longExactWeight_density]

/-- Exact finite long-interval fundamental-lemma consequence of a pair of
certified beta weights.  The sole additive error is the explicit summatory
divisor function through their support level. -/
theorem long_interval_twoClass_of_betaWeightCertificate
    (a : ℤ) (N D : ℕ) {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    {δ : ℚ} (hprime : ∀ p ∈ P, p.Prime)
    (hcanonical : IsCanonicalResidueSystem P Ω)
    (htwo : ∀ p ∈ P, (Ω p).card ≤ 2)
    (hδ : 0 ≤ δ) (cert : LongBetaWeightCertificate D P Ω δ) :
    |((directLongSiftedInterval a N P Ω).card : ℚ) -
        (N : ℚ) * longSieveDensityQ P Ω| ≤
      (N : ℚ) * δ * longSieveDensityQ P Ω +
        (∑ d ∈ Finset.Ioc 0 D, d.divisors.card : ℕ) := by
  let R : ℚ := (∑ d ∈ Finset.Ioc 0 D, d.divisors.card : ℕ)
  have hV := longSieveDensityQ_nonneg hprime hcanonical
  have hN : (0 : ℚ) ≤ N := by positivity
  have hR : 0 ≤ R := by positivity
  have hδV : 0 ≤ δ * longSieveDensityQ P Ω := mul_nonneg hδ hV
  have hlSand := longWeightedAggregateQ_le_card cert.lowerWeight a N
    hprime hcanonical cert.lowerSieve
  have huSand := card_le_longWeightedAggregateQ cert.upperWeight a N
    hprime hcanonical cert.upperSieve
  have hlErr := abs_longWeightedAggregateQ_sub_main_le_budget
    cert.lowerWeight a N hprime hcanonical
  have huErr := abs_longWeightedAggregateQ_sub_main_le_budget
    cert.upperWeight a N hprime hcanonical
  have hlBudget : longWeightedRemainderBudgetQ cert.lowerWeight P Ω ≤ R :=
    longWeightedRemainderBudgetQ_le_sum_card_divisors D hprime htwo
      cert.lowerUnit cert.lowerSupport
  have huBudget : longWeightedRemainderBudgetQ cert.upperWeight P Ω ≤ R :=
    longWeightedRemainderBudgetQ_le_sum_card_divisors D hprime htwo
      cert.upperUnit cert.upperSupport
  have hlErr' :
      |longWeightedAggregateQ cert.lowerWeight a N P Ω -
        (N : ℚ) * longWeightedDensityQ cert.lowerWeight P Ω| ≤ R := by
    rw [← longWeightedMainQ_eq_mul_density]
    exact hlErr.trans hlBudget
  have huErr' :
      |longWeightedAggregateQ cert.upperWeight a N P Ω -
        (N : ℚ) * longWeightedDensityQ cert.upperWeight P Ω| ≤ R := by
    rw [← longWeightedMainQ_eq_mul_density]
    exact huErr.trans huBudget
  have hlMainLower :
      longSieveDensityQ P Ω - δ * longSieveDensityQ P Ω ≤
        longWeightedDensityQ cert.lowerWeight P Ω := by
    linarith [neg_le_of_abs_le cert.lowerMain]
  have huMainUpper :
      longWeightedDensityQ cert.upperWeight P Ω ≤
        longSieveDensityQ P Ω + δ * longSieveDensityQ P Ω := by
    linarith [le_of_abs_le cert.upperMain]
  have hlAggLower :
      (N : ℚ) * (longSieveDensityQ P Ω -
          δ * longSieveDensityQ P Ω) - R ≤
        longWeightedAggregateQ cert.lowerWeight a N P Ω := by
    have herr := (abs_le.mp hlErr').1
    nlinarith [mul_le_mul_of_nonneg_left hlMainLower hN]
  have huAggUpper :
      longWeightedAggregateQ cert.upperWeight a N P Ω ≤
        (N : ℚ) * (longSieveDensityQ P Ω +
          δ * longSieveDensityQ P Ω) + R := by
    have herr := (abs_le.mp huErr').2
    nlinarith [mul_le_mul_of_nonneg_left huMainUpper hN]
  rw [abs_le]
  constructor <;> nlinarith [hδV]

/-- Real logarithmic form of the finite certificate consequence. -/
theorem long_interval_twoClass_of_betaWeightCertificate_real
    (a : ℤ) (N D : ℕ) {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    {δ : ℚ} (hprime : ∀ p ∈ P, p.Prime)
    (hcanonical : IsCanonicalResidueSystem P Ω)
    (htwo : ∀ p ∈ P, (Ω p).card ≤ 2)
    (hδ : 0 ≤ δ) (cert : LongBetaWeightCertificate D P Ω δ) :
    |((directLongSiftedInterval a N P Ω).card : ℝ) -
        (N : ℝ) * (longSieveDensityQ P Ω : ℝ)| ≤
      (N : ℝ) * (δ : ℝ) * (longSieveDensityQ P Ω : ℝ) +
        (D : ℝ) * (1 + Real.log D) := by
  have hfinite := long_interval_twoClass_of_betaWeightCertificate
    a N D hprime hcanonical htwo hδ cert
  have hfiniteR :
      |((directLongSiftedInterval a N P Ω).card : ℝ) -
          (N : ℝ) * (longSieveDensityQ P Ω : ℝ)| ≤
        (N : ℝ) * (δ : ℝ) * (longSieveDensityQ P Ω : ℝ) +
          ((∑ d ∈ Finset.Ioc 0 D, d.divisors.card : ℕ) : ℝ) := by
    exact_mod_cast hfinite
  calc
    |((directLongSiftedInterval a N P Ω).card : ℝ) -
        (N : ℝ) * (longSieveDensityQ P Ω : ℝ)| ≤
      (N : ℝ) * (δ : ℝ) * (longSieveDensityQ P Ω : ℝ) +
        ((∑ d ∈ Finset.Ioc 0 D, d.divisors.card : ℕ) : ℝ) := hfiniteR
    _ ≤ (N : ℝ) * (δ : ℝ) * (longSieveDensityQ P Ω : ℝ) +
        (D : ℝ) * (1 + Real.log D) := by
      gcongr
      exact cast_sum_card_divisors_Ioc_le_mul_one_add_log D

/-- Paper-level square-root support specialization with every endpoint and
epsilon explicit.  Once Rosser certificates with
`δ ≤ exp (-c / β)` are constructed, this is the finite estimate used in the
long-range application. -/
theorem long_interval_twoClass_of_sqrtBetaWeightCertificate
    (a : ℤ) (N D : ℕ) {P : Finset ℕ} {Ω : ℕ → Finset ℕ}
    {δ : ℚ} (hprime : ∀ p ∈ P, p.Prime)
    (hcanonical : IsCanonicalResidueSystem P Ω)
    (htwo : ∀ p ∈ P, (Ω p).card ≤ 2)
    (hδ : 0 ≤ δ) (cert : LongBetaWeightCertificate D P Ω δ)
    (hD : 1 ≤ D) (hlevel : D ≤ Nat.sqrt N)
    {ε : ℝ} (hε : 0 < ε) :
    |((directLongSiftedInterval a N P Ω).card : ℝ) -
        (N : ℝ) * (longSieveDensityQ P Ω : ℝ)| ≤
      (N : ℝ) * (δ : ℝ) * (longSieveDensityQ P Ω : ℝ) +
        Real.sqrt N * (1 + (Real.sqrt N) ^ ε / ε) := by
  have hfinite := long_interval_twoClass_of_betaWeightCertificate
    a N D hprime hcanonical htwo hδ cert
  have hfiniteR :
      |((directLongSiftedInterval a N P Ω).card : ℝ) -
          (N : ℝ) * (longSieveDensityQ P Ω : ℝ)| ≤
        (N : ℝ) * (δ : ℝ) * (longSieveDensityQ P Ω : ℝ) +
          ((∑ d ∈ Finset.Ioc 0 D, d.divisors.card : ℕ) : ℝ) := by
    exact_mod_cast hfinite
  calc
    |((directLongSiftedInterval a N P Ω).card : ℝ) -
        (N : ℝ) * (longSieveDensityQ P Ω : ℝ)| ≤
      (N : ℝ) * (δ : ℝ) * (longSieveDensityQ P Ω : ℝ) +
        ((∑ d ∈ Finset.Ioc 0 D, d.divisors.card : ℕ) : ℝ) := hfiniteR
    _ ≤ (N : ℝ) * (δ : ℝ) * (longSieveDensityQ P Ω : ℝ) +
        Real.sqrt N * (1 + (Real.sqrt N) ^ ε / ε) := by
      gcongr
      exact cast_sum_card_divisors_Ioc_sqrt_level_bound hD hlevel hε

/-- Unconditional finite long-interval two-class beta sieve with a fully
explicit geometrically decaying relative error and logarithmic CRT remainder.
All cutoff, level, and half-open prime-range endpoints are visible. -/
theorem long_interval_twoClass_beta_sieve_geometric
    (a : ℤ) (N D beta z K : ℕ) (Ω : ℕ → Finset ℕ)
    (hD : 1 < D) (hbeta : 2 ≤ beta) (hz : 2 ≤ z) (hzD : z ≤ D)
    (hlogLevel : (beta : ℝ) * Real.log z ≤ Real.log D)
    (hpowLevel : z ^ (K + beta) < D)
    (hcanonical : IsCanonicalResidueSystem (dimensionPrimeRange 2 z) Ω)
    (hνlt : ∀ p ∈ dimensionPrimeRange 2 z, (Ω p).card < p)
    (hνtwo : ∀ p ∈ dimensionPrimeRange 2 z, (Ω p).card ≤ 2)
    (hK : 1 ≤ K)
    (hratio : 2 * longBetaStopRatio beta K ≤ 1) :
    |((directLongSiftedInterval a N (dimensionPrimeRange 2 z) Ω).card : ℝ) -
        (N : ℝ) *
          (longSieveDensityQ (dimensionPrimeRange 2 z) Ω : ℝ)| ≤
      (N : ℝ) *
          (4 * dimensionTwoEulerConstant *
            (longBetaStopRatio beta K) ^ K) *
          (longSieveDensityQ (dimensionPrimeRange 2 z) Ω : ℝ) +
        (D : ℝ) * (1 + Real.log D) := by
  let P := dimensionPrimeRange 2 z
  let δ := longBetaRosserRelativeErrorQ D beta P Ω
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact (mem_dimensionPrimeRange.mp hp).1
  have hsmall : ∀ p ∈ P, p < D := by
    intro p hp
    exact (mem_dimensionPrimeRange.mp hp).2.2.trans_le hzD
  have hδ0 : 0 ≤ δ := longBetaRosserRelativeErrorQ_nonneg hprime hνlt
  let cert : LongBetaWeightCertificate D P Ω δ :=
    concreteLongBetaWeightCertificate Ω hD (by omega) hprime hsmall hνlt
  have hfinite := long_interval_twoClass_of_betaWeightCertificate_real
    a N D hprime hcanonical hνtwo hδ0 cert
  have hδBound : (δ : ℝ) ≤
      4 * dimensionTwoEulerConstant * (longBetaStopRatio beta K) ^ K := by
    exact cast_longBetaRosserRelativeErrorQ_le_geometric Ω hD hbeta hz
      hlogLevel hpowLevel hνlt hνtwo hK hratio
  have hV : (0 : ℝ) ≤ (longSieveDensityQ P Ω : ℝ) := by
    exact_mod_cast longSieveDensityQ_nonneg hprime hcanonical
  change |((directLongSiftedInterval a N P Ω).card : ℝ) -
      (N : ℝ) * (longSieveDensityQ P Ω : ℝ)| ≤ _
  calc
    |((directLongSiftedInterval a N P Ω).card : ℝ) -
        (N : ℝ) * (longSieveDensityQ P Ω : ℝ)| ≤
      (N : ℝ) * (δ : ℝ) * (longSieveDensityQ P Ω : ℝ) +
        (D : ℝ) * (1 + Real.log D) := hfinite
    _ ≤ (N : ℝ) *
          (4 * dimensionTwoEulerConstant *
            (longBetaStopRatio beta K) ^ K) *
          (longSieveDensityQ P Ω : ℝ) +
        (D : ℝ) * (1 + Real.log D) := by
      gcongr

/-- Square-root-level specialization of
`long_interval_twoClass_beta_sieve_geometric`.  For every fixed positive
`ε`, the additive term is explicitly `N^(1/2+ε/2)` up to the displayed
factor, giving the required sound subpolynomial wrapper. -/
theorem long_interval_twoClass_beta_sieve_geometric_sqrt
    (a : ℤ) (N D beta z K : ℕ) (Ω : ℕ → Finset ℕ)
    (hD : 1 < D) (hbeta : 2 ≤ beta) (hz : 2 ≤ z) (hzD : z ≤ D)
    (hlogLevel : (beta : ℝ) * Real.log z ≤ Real.log D)
    (hpowLevel : z ^ (K + beta) < D)
    (hcanonical : IsCanonicalResidueSystem (dimensionPrimeRange 2 z) Ω)
    (hνlt : ∀ p ∈ dimensionPrimeRange 2 z, (Ω p).card < p)
    (hνtwo : ∀ p ∈ dimensionPrimeRange 2 z, (Ω p).card ≤ 2)
    (hK : 1 ≤ K)
    (hratio : 2 * longBetaStopRatio beta K ≤ 1)
    (hsqrtLevel : D ≤ Nat.sqrt N) {ε : ℝ} (hε : 0 < ε) :
    |((directLongSiftedInterval a N (dimensionPrimeRange 2 z) Ω).card : ℝ) -
        (N : ℝ) *
          (longSieveDensityQ (dimensionPrimeRange 2 z) Ω : ℝ)| ≤
      (N : ℝ) *
          (4 * dimensionTwoEulerConstant *
            (longBetaStopRatio beta K) ^ K) *
          (longSieveDensityQ (dimensionPrimeRange 2 z) Ω : ℝ) +
        Real.sqrt N * (1 + (Real.sqrt N) ^ ε / ε) := by
  let P := dimensionPrimeRange 2 z
  let δ := longBetaRosserRelativeErrorQ D beta P Ω
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact (mem_dimensionPrimeRange.mp hp).1
  have hsmall : ∀ p ∈ P, p < D := by
    intro p hp
    exact (mem_dimensionPrimeRange.mp hp).2.2.trans_le hzD
  have hδ0 : 0 ≤ δ := longBetaRosserRelativeErrorQ_nonneg hprime hνlt
  let cert : LongBetaWeightCertificate D P Ω δ :=
    concreteLongBetaWeightCertificate Ω hD (by omega) hprime hsmall hνlt
  have hfinite := long_interval_twoClass_of_sqrtBetaWeightCertificate
    a N D hprime hcanonical hνtwo hδ0 cert hD.le hsqrtLevel hε
  have hδBound : (δ : ℝ) ≤
      4 * dimensionTwoEulerConstant * (longBetaStopRatio beta K) ^ K := by
    exact cast_longBetaRosserRelativeErrorQ_le_geometric Ω hD hbeta hz
      hlogLevel hpowLevel hνlt hνtwo hK hratio
  have hV : (0 : ℝ) ≤ (longSieveDensityQ P Ω : ℝ) := by
    exact_mod_cast longSieveDensityQ_nonneg hprime hcanonical
  change |((directLongSiftedInterval a N P Ω).card : ℝ) -
      (N : ℝ) * (longSieveDensityQ P Ω : ℝ)| ≤ _
  calc
    |((directLongSiftedInterval a N P Ω).card : ℝ) -
        (N : ℝ) * (longSieveDensityQ P Ω : ℝ)| ≤
      (N : ℝ) * (δ : ℝ) * (longSieveDensityQ P Ω : ℝ) +
        Real.sqrt N * (1 + (Real.sqrt N) ^ ε / ε) := hfinite
    _ ≤ (N : ℝ) *
          (4 * dimensionTwoEulerConstant *
            (longBetaStopRatio beta K) ^ K) *
          (longSieveDensityQ P Ω : ℝ) +
        Real.sqrt N * (1 + (Real.sqrt N) ^ ε / ε) := by
      gcongr

/-! ### Paper-facing large-s wrapper -/

/-- The explicit relative-error coefficient used by the diagonal choice
`beta=t+2`, `K=t+1` in the finite beta-sieve theorem. -/
noncomputable def longBetaDiagonalError (t : ℕ) : ℝ :=
  4 * dimensionTwoEulerConstant *
    (longBetaStopRatio (t + 2) (t + 1)) ^ (t + 1)

/-- The numerical small-ratio hypothesis in the finite theorem eventually
holds along the diagonal beta parameters. -/
theorem eventually_longBetaStopRatio_diagonal_small :
    ∀ᶠ t : ℕ in atTop,
      2 * longBetaStopRatio (t + 2) (t + 1) ≤ 1 := by
  have hsmall := tendsto_longBetaStopRatio_diagonal.eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [hsmall] with t ht
  linarith

/-- The explicit diagonal relative-error coefficient tends to zero. -/
theorem tendsto_longBetaDiagonalError :
    Tendsto longBetaDiagonalError atTop (𝓝 0) := by
  let C : ℝ := 4 * dimensionTwoEulerConstant
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by norm_num) dimensionTwoEulerConstant_pos.le
  have hhalfPow : Tendsto (fun t : ℕ ↦ ((1 / 2 : ℝ) ^ (t + 1)))
      atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    simpa [pow_succ] using h.mul_const (1 / 2 : ℝ)
  unfold longBetaDiagonalError
  apply squeeze_zero'
  · filter_upwards with t
    exact mul_nonneg hC0 (pow_nonneg
      (longBetaStopRatio_nonneg (beta := t + 2) (K := t + 1)
        (by omega) (by omega)) _)
  · have hsmall := tendsto_longBetaStopRatio_diagonal.eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    refine hsmall.mono ?_
    intro t ht
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀
        (longBetaStopRatio_nonneg (beta := t + 2) (K := t + 1)
          (by omega) (by omega)) ht.le _)
      hC0
  · simpa [C] using hhalfPow.const_mul C

/-- Composition of the explicit relative error with any diverging integral
sieve-parameter sequence still tends to zero. -/
theorem tendsto_longBetaDiagonalError_comp
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun n ↦ longBetaDiagonalError (t n)) atTop (𝓝 0) :=
  tendsto_longBetaDiagonalError.comp ht

/-- Paper-facing filter form of the long-interval two-class beta sieve.

All finite endpoint and local-residue hypotheses are explicit and required
eventually.  The diverging auxiliary parameter `t` supplies the large-s
regime; `longBetaDiagonalError (t n) → 0`, while the additive term is given
in a separate theorem below as `N^(1/2+o(1))` in the epsilon-power sense. -/
theorem long_interval_twoClass_beta_sieve
    (a : ℕ → ℤ) (N D z t : ℕ → ℕ)
    (Ω : ℕ → ℕ → Finset ℕ) {ε : ℝ} (hε : 0 < ε)
    (ht : Tendsto t atTop atTop)
    (hdata : ∀ᶠ n : ℕ in atTop,
      1 < D n ∧ 2 ≤ z n ∧ z n ≤ D n ∧
      ((t n + 2 : ℕ) : ℝ) * Real.log (z n) ≤ Real.log (D n) ∧
      (z n) ^ ((t n + 1) + (t n + 2)) < D n ∧
      IsCanonicalResidueSystem (dimensionPrimeRange 2 (z n)) (Ω n) ∧
      (∀ p ∈ dimensionPrimeRange 2 (z n), (Ω n p).card < p) ∧
      (∀ p ∈ dimensionPrimeRange 2 (z n), (Ω n p).card ≤ 2) ∧
      D n ≤ Nat.sqrt (N n)) :
    ∀ᶠ n : ℕ in atTop,
      |((directLongSiftedInterval (a n) (N n)
          (dimensionPrimeRange 2 (z n)) (Ω n)).card : ℝ) -
          (N n : ℝ) *
            (longSieveDensityQ (dimensionPrimeRange 2 (z n)) (Ω n) : ℝ)| ≤
        (N n : ℝ) * longBetaDiagonalError (t n) *
            (longSieveDensityQ (dimensionPrimeRange 2 (z n)) (Ω n) : ℝ) +
          Real.sqrt (N n) *
            (1 + (Real.sqrt (N n)) ^ ε / ε) := by
  have hratioEvent := eventually_longBetaStopRatio_diagonal_small.filter_mono ht
  filter_upwards [hdata, hratioEvent] with n hn hratio
  rcases hn with ⟨hD, hz, hzD, hlog, hpow, hcanonical, hνlt, hνtwo, hsqrt⟩
  simpa [longBetaDiagonalError] using
    long_interval_twoClass_beta_sieve_geometric_sqrt
      (a n) (N n) (D n) (t n + 2) (z n) (t n + 1) (Ω n)
      hD (by omega) hz hzD hlog hpow hcanonical hνlt hνtwo
      (by omega) hratio hsqrt hε

/-- The explicit CRT remainder term is `N^(1/2+o(1))` in the sound
epsilon-power sense: for each `δ>0`, using exponent `ε=δ` in the finite
bound is eventually dominated by `N^(1/2+δ)`. -/
theorem eventually_sqrt_additive_le_rpow
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      Real.sqrt N * (1 + (Real.sqrt N) ^ δ / δ) ≤
        (N : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
  have htend : Tendsto (fun N : ℕ ↦
      (N : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp
      tendsto_natCast_atTop_atTop
  have hlarge := (tendsto_atTop.1 htend) (1 + 1 / δ)
  filter_upwards [hlarge, eventually_ge_atTop 1] with N hNlarge hN
  have hxpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hxnonneg : 0 ≤ (N : ℝ) := hxpos.le
  have htpos : 0 < (N : ℝ) ^ (δ / 2) :=
    Real.rpow_pos_of_pos hxpos _
  have ht1 : 1 ≤ (N : ℝ) ^ (δ / 2) := by
    have hdiv0 : 0 < 1 / δ := one_div_pos.mpr hδ
    linarith
  have hquad : 1 + (N : ℝ) ^ (δ / 2) / δ ≤
      ((N : ℝ) ^ (δ / 2)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hNlarge htpos.le
    have hdiv0 : 0 < 1 / δ := one_div_pos.mpr hδ
    rw [mul_add, mul_one] at hmul
    have htDiv : (N : ℝ) ^ (δ / 2) * (1 / δ) =
        (N : ℝ) ^ (δ / 2) / δ := by ring
    rw [htDiv] at hmul
    nlinarith
  rw [Real.sqrt_eq_rpow]
  have hsqrtPow : (((N : ℝ) ^ ((1 : ℝ) / 2)) ^ δ) =
      (N : ℝ) ^ (δ / 2) := by
    rw [← Real.rpow_mul hxnonneg]
    congr 1
    ring
  rw [hsqrtPow]
  rw [Real.rpow_add hxpos]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hxnonneg _)
  calc
    1 + (N : ℝ) ^ (δ / 2) / δ ≤
        ((N : ℝ) ^ (δ / 2)) ^ 2 := hquad
    _ = (N : ℝ) ^ δ := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul hxnonneg]
      congr 1
      ring

/-! ### Derivation from the paper's `beta_N` hypotheses -/

/-- Integral large-s parameter extracted from a positive real power exponent.
The factor `16` leaves uniform room for both Rosser cutoff inequalities. -/
noncomputable def paperBetaParameter (β : ℝ) : ℕ :=
  ⌊β⁻¹ / 16⌋₊

/-- If `β_N → 0` through positive values, the integral paper beta
parameter tends to infinity. -/
theorem tendsto_paperBetaParameter
    {β : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝[>] 0)) :
    Tendsto (fun n ↦ paperBetaParameter (β n)) atTop atTop := by
  have hinv : Tendsto (fun n ↦ (β n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hβ
  have hscaled : Tendsto (fun n ↦ (β n)⁻¹ / 16) atTop atTop := by
    simpa [div_eq_mul_inv] using
      hinv.atTop_mul_const (show (0 : ℝ) < (16 : ℝ)⁻¹ by norm_num)
  have hfloor := tendsto_nat_floor_atTop.comp hscaled
  change Tendsto (fun n ↦ ⌊(β n)⁻¹ / 16⌋₊) atTop atTop at hfloor
  exact hfloor

/-- A concrete lower logarithmic bound for the natural square-root level.
For `N≥9`, the integer square root already exceeds `N^(1/3)`. -/
theorem one_third_log_lt_log_natSqrt {N : ℕ} (hN : 9 ≤ N) :
    (1 / 3 : ℝ) * Real.log (N : ℝ) <
      Real.log ((Nat.sqrt N : ℕ) : ℝ) := by
  let s := Nat.sqrt N
  have hs3 : 3 ≤ s := by
    rw [Nat.le_sqrt]
    omega
  have hNsCube : N < s ^ 3 := by
    have hsucc := Nat.lt_succ_sqrt' N
    have hpoly : (s + 1) ^ 2 ≤ s ^ 3 := by nlinarith
    exact hsucc.trans_le hpoly
  have hlog := Real.strictMonoOn_log
    (show (0 : ℝ) < (N : ℝ) by exact_mod_cast (show 0 < N by omega))
    (show (0 : ℝ) < ((s : ℝ) ^ 3) by positivity)
    (by exact_mod_cast hNsCube)
  rw [Real.log_pow] at hlog
  norm_num at hlog ⊢
  linarith

/-- Pointwise arithmetic bridge from a small exponent `β` and the power
bound `log z ≤ β log N` to both finite hypotheses of the beta-sieve
theorem at the exact natural square-root level. -/
theorem paperBetaParameter_finite_conditions
    {N z : ℕ} {β : ℝ}
    (hN : 9 ≤ N) (hz : 2 ≤ z)
    (hβpos : 0 < β) (hβsmall : β ≤ 1 / 32)
    (hzPower : Real.log (z : ℝ) ≤ β * Real.log (N : ℝ)) :
    let t := paperBetaParameter β
    ((t + 2 : ℕ) : ℝ) * Real.log (z : ℝ) ≤
        Real.log ((Nat.sqrt N : ℕ) : ℝ) ∧
      z ^ ((t + 1) + (t + 2)) < Nat.sqrt N := by
  let t := paperBetaParameter β
  change ((t + 2 : ℕ) : ℝ) * Real.log (z : ℝ) ≤
      Real.log ((Nat.sqrt N : ℕ) : ℝ) ∧
    z ^ ((t + 1) + (t + 2)) < Nat.sqrt N
  have hβnonneg : 0 ≤ β := hβpos.le
  have hlogN : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have htcast : (t : ℝ) ≤ β⁻¹ / 16 := by
    dsimp only [t, paperBetaParameter]
    exact Nat.floor_le (div_nonneg (inv_nonneg.mpr hβnonneg)
      (show (0 : ℝ) ≤ 16 by norm_num))
  have htβ : (t : ℝ) * β ≤ 1 / 16 := by
    calc
      (t : ℝ) * β ≤ (β⁻¹ / 16) * β :=
        mul_le_mul_of_nonneg_right htcast hβnonneg
      _ = 1 / 16 := by field_simp
  have hcoefOne : (((t + 2 : ℕ) : ℝ) * β) ≤ 1 / 8 := by
    norm_num [Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hcoefTwo : ((((t + 1) + (t + 2) : ℕ) : ℝ) * β) < 1 / 3 := by
    norm_num [Nat.cast_add, Nat.cast_ofNat]
    nlinarith
  have hroot := one_third_log_lt_log_natSqrt hN
  constructor
  · apply le_of_lt
    calc
      (((t + 2 : ℕ) : ℝ) * Real.log (z : ℝ)) ≤
          ((t + 2 : ℕ) : ℝ) * (β * Real.log (N : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hzPower (by positivity)
      _ = ((((t + 2 : ℕ) : ℝ) * β) * Real.log (N : ℝ)) := by ring
      _ ≤ (1 / 8 : ℝ) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right hcoefOne hlogN
      _ < (1 / 3 : ℝ) * Real.log (N : ℝ) := by
        have hlogNpos := Real.log_pos
          (by exact_mod_cast (show 1 < N by omega) : (1 : ℝ) < N)
        nlinarith
      _ < Real.log ((Nat.sqrt N : ℕ) : ℝ) := hroot
  · have hlogPow :
        Real.log (((z ^ ((t + 1) + (t + 2)) : ℕ) : ℝ)) <
          Real.log ((Nat.sqrt N : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
      calc
        ((((t + 1) + (t + 2) : ℕ) : ℝ) * Real.log (z : ℝ)) ≤
            (((t + 1) + (t + 2) : ℕ) : ℝ) *
              (β * Real.log (N : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hzPower (by positivity)
        _ = (((((t + 1) + (t + 2) : ℕ) : ℝ) * β) *
              Real.log (N : ℝ)) := by ring
        _ < (1 / 3 : ℝ) * Real.log (N : ℝ) := by
          exact mul_lt_mul_of_pos_right hcoefTwo
            (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))
        _ < Real.log ((Nat.sqrt N : ℕ) : ℝ) := hroot
    have hzpowPos : (0 : ℝ) < (z ^ ((t + 1) + (t + 2)) : ℕ) := by
      exact_mod_cast pow_pos (by omega : 0 < z) _
    have hrootPos : (0 : ℝ) < (Nat.sqrt N : ℕ) := by
      exact_mod_cast (show 0 < Nat.sqrt N by
        have : 3 ≤ Nat.sqrt N := by rw [Nat.le_sqrt]; omega
        omega)
    have hcast : ((z ^ ((t + 1) + (t + 2)) : ℕ) : ℝ) <
        (Nat.sqrt N : ℕ) :=
      (Real.strictMonoOn_log.lt_iff_lt hzpowPos hrootPos).mp hlogPow
    exact_mod_cast hcast

private theorem twice_tendsto_nhdsGT_zero
    {β : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝[>] 0)) :
    Tendsto (fun n ↦ 2 * β n) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hzero : Tendsto β atTop (𝓝 0) := hβ.mono_right inf_le_left
    simpa using hzero.const_mul 2
  · have hpos := hβ.eventually self_mem_nhdsWithin
    filter_upwards [hpos] with n hn
    exact mul_pos (by norm_num) hn

/-- The relative coefficient in the paper's closed-endpoint specialization
tends to zero under `β_N → 0+`. -/
theorem tendsto_paper_long_interval_relativeError
    {β : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝[>] 0)) :
    Tendsto (fun n ↦
      longBetaDiagonalError (paperBetaParameter (2 * β n))) atTop (𝓝 0) := by
  apply tendsto_longBetaDiagonalError_comp
  exact tendsto_paperBetaParameter (twice_tendsto_nhdsGT_zero hβ)

/-- Concrete exponential large-s bound for the paper's relative coefficient.
Once the diagonal numerical ratio is at most `1/2`, one may take
`C = 4 * dimensionTwoEulerConstant` and `c = log 2 / 32`. -/
theorem longBetaDiagonalError_le_exp_paper
    {β : ℝ} (hβ : 0 < β)
    (hratio : 2 * longBetaStopRatio
      (paperBetaParameter (2 * β) + 2)
      (paperBetaParameter (2 * β) + 1) ≤ 1) :
    longBetaDiagonalError (paperBetaParameter (2 * β)) ≤
      4 * dimensionTwoEulerConstant *
        Real.exp (-(Real.log 2) / (32 * β)) := by
  let t := paperBetaParameter (2 * β)
  have hrnonneg : 0 ≤ longBetaStopRatio (t + 2) (t + 1) :=
    longBetaStopRatio_nonneg (by omega) (by omega)
  have hrhalf : longBetaStopRatio (t + 2) (t + 1) ≤ 1 / 2 := by
    linarith
  have hCnonneg : 0 ≤ 4 * dimensionTwoEulerConstant :=
    mul_nonneg (by norm_num) dimensionTwoEulerConstant_pos.le
  have hpow : (longBetaStopRatio (t + 2) (t + 1)) ^ (t + 1) ≤
      (1 / 2 : ℝ) ^ (t + 1) :=
    pow_le_pow_left₀ hrnonneg hrhalf _
  have hfloorRaw := Nat.lt_floor_add_one ((2 * β)⁻¹ / 16)
  have hscale : (2 * β)⁻¹ / 16 = 1 / (32 * β) := by
    field_simp
    ring
  have hfloor : 1 / (32 * β) < ((t + 1 : ℕ) : ℝ) := by
    change 1 / (32 * β) < ((paperBetaParameter (2 * β) + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    change 1 / (32 * β) < (⌊(2 * β)⁻¹ / 16⌋₊ : ℝ) + 1
    simpa only [hscale] using hfloorRaw
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalfExp : (1 / 2 : ℝ) ^ (t + 1) ≤
      Real.exp (-(Real.log 2) / (32 * β)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    rw [show Real.log (1 / 2 : ℝ) = -Real.log 2 by
      rw [one_div, Real.log_inv]]
    have hmul : -(Real.log 2) * (((t + 1 : ℕ) : ℝ)) <
        -(Real.log 2) * (1 / (32 * β)) :=
      mul_lt_mul_of_neg_left hfloor (by linarith)
    calc
      -(Real.log 2) * (((t + 1 : ℕ) : ℝ)) ≤
          -(Real.log 2) * (1 / (32 * β)) := hmul.le
      _ = -(Real.log 2) / (32 * β) := by ring
  unfold longBetaDiagonalError
  dsimp only [t] at hpow hhalfExp ⊢
  exact mul_le_mul_of_nonneg_left (hpow.trans hhalfExp) hCnonneg

/-- Uniform exponential form of the paper's beta-sieve relative error:
eventually `E_N ≤ C exp (-c / β_N)` with the explicit absolute constants
`C = 4 * dimensionTwoEulerConstant` and `c = log 2 / 32`. -/
theorem eventually_paper_long_interval_relativeError_le_exp
    {β : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝[>] 0)) :
    ∀ᶠ n : ℕ in atTop,
      longBetaDiagonalError (paperBetaParameter (2 * β n)) ≤
        4 * dimensionTwoEulerConstant *
          Real.exp (-(Real.log 2) / (32 * β n)) := by
  have hpos := hβ.eventually self_mem_nhdsWithin
  have ht := tendsto_paperBetaParameter (twice_tendsto_nhdsGT_zero hβ)
  have hratio := eventually_longBetaStopRatio_diagonal_small.filter_mono ht
  filter_upwards [hpos, hratio] with n hβn hratio
  exact longBetaDiagonalError_le_exp_paper hβn hratio

/-- Exact closed-endpoint form of the paper's long-interval two-class beta
sieve.  The hypotheses are precisely the asymptotic power regime:

* `N → ∞`;
* `β_N → 0` through positive values;
* `β_N log N → ∞`;
* `2 ≤ z_N ≤ N^{β_N}`;
* at most two canonical forbidden residues at every prime `p ≤ z_N`, with
  fewer than all residues forbidden.

The exact prime set is `[2,z_N+1)`, hence literally `p ≤ z_N`.  The relative
coefficient tends to zero by `tendsto_paper_long_interval_relativeError`, and
the additive term is `N^(1/2+o(1))` by
`eventually_sqrt_additive_le_rpow`. -/
theorem paper_long_interval_twoClass_beta_sieve
    (a : ℕ → ℤ) (N z : ℕ → ℕ) (β : ℕ → ℝ)
    (Ω : ℕ → ℕ → Finset ℕ) {ε : ℝ} (hε : 0 < ε)
    (hN : Tendsto N atTop atTop)
    (hβ : Tendsto β atTop (𝓝[>] 0))
    (hβlog : Tendsto (fun n ↦ β n * Real.log (N n : ℝ)) atTop atTop)
    (hdata : ∀ᶠ n : ℕ in atTop,
      2 ≤ z n ∧ (z n : ℝ) ≤ (N n : ℝ) ^ (β n) ∧
      IsCanonicalResidueSystem (dimensionPrimeRange 2 (z n + 1)) (Ω n) ∧
      (∀ p ∈ dimensionPrimeRange 2 (z n + 1), (Ω n p).card < p) ∧
      (∀ p ∈ dimensionPrimeRange 2 (z n + 1), (Ω n p).card ≤ 2)) :
    ∀ᶠ n : ℕ in atTop,
      |((directLongSiftedInterval (a n) (N n)
          (dimensionPrimeRange 2 (z n + 1)) (Ω n)).card : ℝ) -
          (N n : ℝ) *
            (longSieveDensityQ (dimensionPrimeRange 2 (z n + 1)) (Ω n) : ℝ)| ≤
        (N n : ℝ) *
            longBetaDiagonalError (paperBetaParameter (2 * β n)) *
            (longSieveDensityQ (dimensionPrimeRange 2 (z n + 1)) (Ω n) : ℝ) +
          Real.sqrt (N n) *
            (1 + (Real.sqrt (N n)) ^ ε / ε) := by
  let βeff : ℕ → ℝ := fun n ↦ 2 * β n
  let t : ℕ → ℕ := fun n ↦ paperBetaParameter (βeff n)
  have hβeff : Tendsto βeff atTop (𝓝[>] 0) := by
    exact twice_tendsto_nhdsGT_zero hβ
  have ht : Tendsto t atTop atTop := tendsto_paperBetaParameter hβeff
  have hzero : Tendsto β atTop (𝓝 0) := hβ.mono_right inf_le_left
  have hβpos := hβ.eventually self_mem_nhdsWithin
  have hβsmall := hzero.eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 64 by norm_num))
  have hNlarge := (tendsto_atTop.1 hN) 9
  have hloglarge := (tendsto_atTop.1 hβlog) (Real.log 2)
  have hfinite : ∀ᶠ n : ℕ in atTop,
      1 < Nat.sqrt (N n) ∧ 2 ≤ z n + 1 ∧
      z n + 1 ≤ Nat.sqrt (N n) ∧
      ((t n + 2 : ℕ) : ℝ) * Real.log (z n + 1 : ℕ) ≤
        Real.log (Nat.sqrt (N n) : ℕ) ∧
      (z n + 1) ^ ((t n + 1) + (t n + 2)) < Nat.sqrt (N n) ∧
      IsCanonicalResidueSystem (dimensionPrimeRange 2 (z n + 1)) (Ω n) ∧
      (∀ p ∈ dimensionPrimeRange 2 (z n + 1), (Ω n p).card < p) ∧
      (∀ p ∈ dimensionPrimeRange 2 (z n + 1), (Ω n p).card ≤ 2) ∧
      Nat.sqrt (N n) ≤ Nat.sqrt (N n) := by
    filter_upwards [hdata, hNlarge, hβpos, hβsmall, hloglarge] with
      n hn hNn hβn hβsmalln hloglargeN
    rcases hn with ⟨hzn, hzPow, hcanonical, hνlt, hνtwo⟩
    have hNpos : (0 : ℝ) < N n := by
      exact_mod_cast (show 0 < N n by omega)
    have hzpos : (0 : ℝ) < z n := by
      exact_mod_cast (show 0 < z n by omega)
    have hzLog : Real.log (z n : ℝ) ≤
        β n * Real.log (N n : ℝ) := by
      calc
        Real.log (z n : ℝ) ≤ Real.log ((N n : ℝ) ^ (β n)) :=
          Real.log_le_log hzpos hzPow
        _ = β n * Real.log (N n : ℝ) := Real.log_rpow hNpos _
    have hzSuccLe : ((z n + 1 : ℕ) : ℝ) ≤ 2 * (z n : ℝ) := by
      exact_mod_cast (show z n + 1 ≤ 2 * z n by omega)
    have hzSuccPos : (0 : ℝ) < ((z n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < z n + 1 by omega)
    have hlogSucc : Real.log (z n + 1 : ℕ) ≤
        βeff n * Real.log (N n : ℝ) := by
      calc
        Real.log (z n + 1 : ℕ) ≤ Real.log (2 * (z n : ℝ)) :=
          Real.log_le_log hzSuccPos hzSuccLe
        _ = Real.log 2 + Real.log (z n : ℝ) := by
          rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hzpos.ne']
        _ ≤ β n * Real.log (N n : ℝ) +
            β n * Real.log (N n : ℝ) :=
          add_le_add hloglargeN hzLog
        _ = βeff n * Real.log (N n : ℝ) := by
          simp only [βeff]
          ring
    have hβeffPos : 0 < βeff n := by
      exact mul_pos (by norm_num) hβn
    have hβeffSmall : βeff n ≤ 1 / 32 := by
      simp only [βeff]
      linarith
    have hconditions := paperBetaParameter_finite_conditions
      (N := N n) (z := z n + 1) hNn (by omega) hβeffPos hβeffSmall hlogSucc
    change let u := t n
      ((u + 2 : ℕ) : ℝ) * Real.log (z n + 1 : ℕ) ≤
          Real.log (Nat.sqrt (N n) : ℕ) ∧
        (z n + 1) ^ ((u + 1) + (u + 2)) < Nat.sqrt (N n) at hconditions
    dsimp only at hconditions
    have hzRoot : z n + 1 ≤ Nat.sqrt (N n) := by
      have hzPowLe : z n + 1 ≤
          (z n + 1) ^ ((t n + 1) + (t n + 2)) :=
        Nat.le_pow (by omega)
      exact hzPowLe.trans hconditions.2.le
    have hrootLarge : 1 < Nat.sqrt (N n) := by
      have : 3 ≤ Nat.sqrt (N n) := by
        rw [Nat.le_sqrt]
        omega
      omega
    exact ⟨hrootLarge, by omega, hzRoot, hconditions.1, hconditions.2,
      hcanonical, hνlt, hνtwo, le_rfl⟩
  simpa [t, βeff] using long_interval_twoClass_beta_sieve
    a N (fun n ↦ Nat.sqrt (N n)) (fun n ↦ z n + 1) t Ω hε ht hfinite

/-! ### Appendix proposition: long-interval forbidden residue classes -/

/-- The primes in the appendix proposition, with the literal closed endpoint
`p ≤ z`.  Internally this is the already-developed half-open range `[2,z+1)`. -/
def appendixPrimeRange (z : ℕ) : Finset ℕ :=
  dimensionPrimeRange 2 (z + 1)

@[simp]
theorem mem_appendixPrimeRange {z p : ℕ} :
    p ∈ appendixPrimeRange z ↔ p.Prime ∧ p ≤ z := by
  simp only [appendixPrimeRange, mem_dimensionPrimeRange]
  constructor
  · rintro ⟨hp, _, hpz⟩
    exact ⟨hp, by omega⟩
  · rintro ⟨hp, hpz⟩
    exact ⟨hp, hp.two_le, by omega⟩

/-- The appendix's finite local product
`V_Ω(z) = ∏_{p≤z}(1-|Ω_p|/p)` as a real number. -/
noncomputable def appendixLongIntervalProduct
    (z : ℕ) (Ω : ℕ → Finset ℕ) : ℝ :=
  ∏ p ∈ appendixPrimeRange z,
    (1 - ((Ω p).card : ℝ) / (p : ℝ))

/-- The proposition-facing real Euler product is exactly the cast of the
finite rational density used by the CRT/beta-sieve implementation. -/
theorem appendixLongIntervalProduct_eq_density
    (z : ℕ) (Ω : ℕ → Finset ℕ) :
    appendixLongIntervalProduct z Ω =
      (longSieveDensityQ (appendixPrimeRange z) Ω : ℝ) := by
  unfold appendixLongIntervalProduct longSieveDensityQ
  push_cast
  rfl

/-- Paper-faithful local hypotheses for the appendix residue proposition:
canonical representatives, strict admissibility, and at most two forbidden
classes at every prime `p ≤ z`. -/
def IsAppendixLongIntervalResidueSystem
    (z : ℕ) (Ω : ℕ → Finset ℕ) : Prop :=
  IsCanonicalResidueSystem (appendixPrimeRange z) Ω ∧
    (∀ p ∈ appendixPrimeRange z, (Ω p).card < p) ∧
    (∀ p ∈ appendixPrimeRange z, (Ω p).card ≤ 2)

/-- Explicit absolute multiplier `C` in the appendix's relative error. -/
noncomputable def appendixLongIntervalRelativeConstant : ℝ :=
  4 * dimensionTwoEulerConstant

/-- Explicit positive exponent constant `c` in the appendix's relative
error `C exp(-c/β_N)`. -/
noncomputable def appendixLongIntervalExponentConstant : ℝ :=
  Real.log 2 / 32

/-- Positivity of the explicit appendix relative-error multiplier. -/
theorem appendixLongIntervalRelativeConstant_pos :
    0 < appendixLongIntervalRelativeConstant := by
  exact mul_pos (by norm_num) dimensionTwoEulerConstant_pos

/-- Positivity of the explicit appendix exponential-decay constant. -/
theorem appendixLongIntervalExponentConstant_pos :
    0 < appendixLongIntervalExponentConstant := by
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

/-- Proposition-facing conclusion of `prop:appendix-long-interval-residue`.
For every positive epsilon-power loss `δ`, the absolute error is eventually
bounded by the explicit relative term
`N * C * exp(-c/β_N) * V_Ω(z_N)` plus `N^(1/2+δ)`.  Quantifying over every
`δ>0` is the sound meaning of the paper's `N^(1/2+o(1))`. -/
def AppendixLongIntervalResidueEstimate
    (a : ℕ → ℤ) (N z : ℕ → ℕ) (β : ℕ → ℝ)
    (Ω : ℕ → ℕ → Finset ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop,
      |((directLongSiftedInterval (a n) (N n)
          (appendixPrimeRange (z n)) (Ω n)).card : ℝ) -
          (N n : ℝ) * appendixLongIntervalProduct (z n) (Ω n)| ≤
        (N n : ℝ) *
            (appendixLongIntervalRelativeConstant *
              Real.exp (-appendixLongIntervalExponentConstant / β n)) *
            appendixLongIntervalProduct (z n) (Ω n) +
          (N n : ℝ) ^ ((1 : ℝ) / 2 + δ)

/-- `prop:appendix-long-interval-residue`, independently packaged in the
appendix's notation and derived from `paper_long_interval_twoClass_beta_sieve`.

The interval begins at the arbitrary integer `a n` and has exact length
`N n`; the prime endpoint is literally `p ≤ z n`.  The hypotheses
`β_N →0+` and `β_N log N → ∞` are retained because they are necessary for
the large-s conclusion stated in the paper. -/
theorem appendix_long_interval_residue
    (a : ℕ → ℤ) (N z : ℕ → ℕ) (β : ℕ → ℝ)
    (Ω : ℕ → ℕ → Finset ℕ)
    (hN : Tendsto N atTop atTop)
    (hβ : Tendsto β atTop (𝓝[>] 0))
    (hβlog : Tendsto (fun n ↦ β n * Real.log (N n : ℝ)) atTop atTop)
    (hzPower : ∀ᶠ n : ℕ in atTop,
      2 ≤ z n ∧ (z n : ℝ) ≤ (N n : ℝ) ^ (β n))
    (hΩ : ∀ᶠ n : ℕ in atTop,
      IsAppendixLongIntervalResidueSystem (z n) (Ω n)) :
    AppendixLongIntervalResidueEstimate a N z β Ω := by
  intro δ hδ
  have hdata : ∀ᶠ n : ℕ in atTop,
      2 ≤ z n ∧ (z n : ℝ) ≤ (N n : ℝ) ^ (β n) ∧
      IsCanonicalResidueSystem (dimensionPrimeRange 2 (z n + 1)) (Ω n) ∧
      (∀ p ∈ dimensionPrimeRange 2 (z n + 1), (Ω n p).card < p) ∧
      (∀ p ∈ dimensionPrimeRange 2 (z n + 1), (Ω n p).card ≤ 2) := by
    filter_upwards [hzPower, hΩ] with n hz hsys
    rcases hsys with ⟨hcanonical, hlt, htwo⟩
    simpa only [appendixPrimeRange] using
      ⟨hz.1, hz.2, hcanonical, hlt, htwo⟩
  have hfinite := paper_long_interval_twoClass_beta_sieve
    a N z β Ω hδ hN hβ hβlog hdata
  have hexp := eventually_paper_long_interval_relativeError_le_exp hβ
  have hadd := eventually_sqrt_additive_le_rpow hδ
  have haddComp := hadd.filter_mono hN
  filter_upwards [hfinite, hexp, haddComp, hΩ] with n hfiniteN hexpN haddN hsys
  rcases hsys with ⟨hcanonical, _, _⟩
  have hprime : ∀ p ∈ appendixPrimeRange (z n), p.Prime := by
    intro p hp
    exact (mem_appendixPrimeRange.mp hp).1
  have hVQ := longSieveDensityQ_nonneg hprime hcanonical
  have hV : 0 ≤ appendixLongIntervalProduct (z n) (Ω n) := by
    rw [appendixLongIntervalProduct_eq_density]
    exact_mod_cast hVQ
  rw [← appendixPrimeRange,
    ← appendixLongIntervalProduct_eq_density] at hfiniteN
  calc
    |((directLongSiftedInterval (a n) (N n)
        (appendixPrimeRange (z n)) (Ω n)).card : ℝ) -
        (N n : ℝ) * appendixLongIntervalProduct (z n) (Ω n)| ≤
      (N n : ℝ) *
          longBetaDiagonalError (paperBetaParameter (2 * β n)) *
          appendixLongIntervalProduct (z n) (Ω n) +
        Real.sqrt (N n) *
          (1 + (Real.sqrt (N n)) ^ δ / δ) := hfiniteN
    _ ≤ (N n : ℝ) *
          (appendixLongIntervalRelativeConstant *
            Real.exp (-appendixLongIntervalExponentConstant / β n)) *
          appendixLongIntervalProduct (z n) (Ω n) +
        (N n : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ hV
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [appendixLongIntervalRelativeConstant,
          appendixLongIntervalExponentConstant]
        convert hexpN using 1
        congr 2
        simp only [div_eq_mul_inv]
        ring_nf
      · exact haddN

end

end ErdosAverageCertificates
