module
public import OddBlocker

@[expose] public section
namespace Erdos460.ResidueBands
open Finset ProblemSpec OddBlocker

/-- Candidates are indexed by m, with offset a = n - m in (L,2L].
All tests here are finite residue comparisons. -/
def candidates (n L : ℕ) :=
  (Ico 1 n).filter fun m => L < n - m ∧ n - m ≤ 2 * L ∧
    ∀ p < L+1, p.Prime → (n-m) % p ≠ n % p

/-- Image counts coincident hits once, including hits from distinct primes. -/
def hits (n L : ℕ) :=
  (gates n L (2*L)).image fun p => n - slot n p

def free (n L : ℕ) := candidates n L \ hits n L

private theorem small {n m L : ℕ} (hm : m < n) :
    (∀ p < L+1, p.Prime → (n-m) % p ≠ n % p) ↔ Rough m L := by
  have e : ∀ p : ℕ, (n-m) % p = n % p ↔ p ∣ m := by
    intro p
    change (n-m ≡ n [MOD p]) ↔ _
    rw [Nat.modEq_iff_dvd' (by omega), Nat.sub_sub_self hm.le]
  constructor
  · intro h
    right
    intro p hp hd
    by_contra! hle
    exact h p (by omega) hp ((e p).2 hd)
  · intro h p hpl hp he
    have hd := (e p).1 he
    rcases h with rfl | h
    · exact hp.not_dvd_one hd
    · have := h p hp hd
      omega

/-- A slot hitting a positive translate always witnesses exclusion,
even if the prime is not its least divisor. -/
theorem excluded {n p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (he : n - slot n p = m) : m ∉ roughSet n := by
  classical
  have hs : slot n p ≤ n := by omega
  have hmod : slot n p ≡ n [MOD p] := by
    change (p + n % (2*p)) % p = n % p
    rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
      Nat.mod_mod_of_dvd n (dvd_mul_left p 2)]
  have hd : p ∣ m := he ▸ (Nat.modEq_iff_dvd' hs).mp hmod
  intro h
  have r : Rough m (n-m) := (mem_filter.mp h).2
  have hne : m ≠ 1 := fun h1 => hp.not_dvd_one (h1 ▸ hd)
  have := r.resolve_left hne p hp hd
  unfold slot at *
  omega

theorem exact_band (n L : ℕ) (hl : 2 ≤ L) :
    free n L = (roughSet n).filter fun m => L < n-m ∧ n-m ≤ 2*L := by
  classical
  ext m
  constructor
  · intro h
    obtain ⟨hc, hh⟩ := mem_sdiff.mp h
    obtain ⟨hi, h1, h2, h3⟩ := mem_filter.mp hc
    have hm := (mem_Ico.mp hi).2
    refine mem_filter.mpr ⟨?_, h1, h2⟩
    by_contra hb
    obtain ⟨hg, he⟩ := locate hl (show 2*L ≤ 3*L by omega) hi h2 ((small hm).1 h3) hb
    exact hh (mem_image.mpr ⟨_, hg, by rw [← he, Nat.sub_sub_self hm.le]⟩)
  · intro h
    obtain ⟨hr, h1, h2⟩ := mem_filter.mp h
    have hx : m ∈ Ico 1 n ∧ Rough m (n-m) := mem_filter.mp hr
    have hi := mem_Ico.mp hx.1
    have r : Rough m L := hx.2.imp_right fun f p hp hd => h1.trans (f p hp hd)
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx.1,h1,h2,(small hi.2).2 r⟩, ?_⟩
    intro hh
    obtain ⟨p, hg, he⟩ := mem_image.mp hh
    exact excluded (mem_filter.mp hg).2.1 hi.1 he hr

-- Both 5 and 7 hit m = 35. Only m = 37 survives.
example : hits 42 4 = {35} ∧ free 42 4 = {37} := by decide
example : free 0 2 = ∅ ∧ free 1 2 = ∅ ∧ free 4 2 = {1} := by decide

noncomputable def density (n L : ℕ) : ℝ := ((free n L).card : ℝ) / L

private theorem bounds (n L : ℕ) (hl : 2 ≤ L) :
    density n L ≤ 2 * weight n (free n L) ∧ weight n (free n L) ≤ density n L := by
  have eq : density n L = ∑ _m ∈ free n L, (1 : ℝ) / L := by
    simp [density, div_eq_mul_inv]
  rw [eq, weight, mul_sum]
  have pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  constructor
  · refine sum_le_sum fun m hm => ?_
    obtain ⟨_, h1, h2, _⟩ := mem_filter.mp (mem_sdiff.mp hm).1
    have ha : (0 : ℝ) < (↑(n-m) : ℝ) := by exact_mod_cast (show 0 < n-m by omega)
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ pos ha, one_mul]
    exact_mod_cast h2
  · refine sum_le_sum fun m hm => ?_
    have h1 := (mem_filter.mp (mem_sdiff.mp hm).1).2.1
    exact one_div_le_one_div_of_le pos (by exact_mod_cast h1.le)

noncomputable def initial (n L : ℕ) := (roughSet n).filter fun m => n-m ≤ L

private theorem step (n L : ℕ) (hl : 2 ≤ L) :
    weight n (initial n (2*L)) = weight n (initial n L) + weight n (free n L) := by
  rw [exact_band n L hl]
  let B := (roughSet n).filter fun m => L < n-m ∧ n-m ≤ 2*L
  have eq : initial n (2*L) = initial n L ∪ B := by
    ext m
    simp only [initial, B, mem_union, mem_filter]
    by_cases h : m ∈ roughSet n <;> simp [h]
    omega
  have hd : Disjoint (initial n L) B := by
    refine disjoint_left.mpr fun m hm hb => ?_
    exact (mem_filter.mp hb).2.1.not_ge (mem_filter.mp hm).2
  rw [eq, weight, sum_union hd]
  rfl

private theorem head_le (n : ℕ) : weight n (initial n 2) ≤ 2 := by
  classical
  have ht : ∀ m ∈ initial n 2, m < n ∧ n-m ≤ 2 := by
    intro m hm
    obtain ⟨hr, h⟩ := mem_filter.mp hm
    exact ⟨(mem_Ico.mp (mem_filter.mp hr).1).2,h⟩
  have sub : initial n 2 ⊆ {n-1,n-2} := by
    intro m hm
    have := ht m hm
    simp only [mem_insert, mem_singleton]
    omega
  have hc : (initial n 2).card ≤ 2 := by
    refine (card_le_card sub).trans ?_
    exact (card_insert_le _ _).trans (by simp)
  calc
    _ ≤ ∑ _m ∈ initial n 2, (1 : ℝ) := by
      refine sum_le_sum fun m hm => ?_
      have := ht m hm
      have h : (1 : ℝ) ≤ ↑(n-m) := by exact_mod_cast (show 1 ≤ n-m by omega)
      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h
    _ ≤ 2 := by simpa using (show ((initial n 2).card : ℝ) ≤ 2 by exact_mod_cast hc)

/-- Only logarithmically many bands, starting with (2,4]. -/
noncomputable def score (n : ℕ) : ℝ :=
  ∑ i ∈ range (Nat.log 2 n), density n (2^(i+1))

/-- Both inequalities hold at the same endpoint, with no density exception. -/
theorem sandwich (n : ℕ) :
    score n ≤ 2 * forcedWeight n ∧ forcedWeight n ≤ score n + 2 := by
  classical
  have aux (k : ℕ) :
      (∑ i ∈ range k, density n (2^(i+1))) ≤ 2 * weight n (initial n (2^(k+1))) ∧
      weight n (initial n (2^(k+1))) ≤ (∑ i ∈ range k, density n (2^(i+1))) + 2 := by
    induction k with
    | zero =>
      simp only [range_zero, sum_empty, zero_add, pow_one]
      exact ⟨by unfold weight; positivity, head_le n⟩
    | succ k ih =>
      have hl : 2 ≤ 2^(k+1) := by
        rw [pow_succ]
        have : 0 < (2:ℕ)^k := by positivity
        omega
      have he : (2:ℕ)^(k.succ+1) = 2 * 2^(k+1) := by rw [pow_succ' _ k.succ]
      rw [sum_range_succ, he, step n _ hl]
      obtain ⟨h₁,h₂⟩ := bounds n _ hl
      constructor <;> linarith [ih.1, ih.2]
  have eq : initial n (2^(Nat.log 2 n + 1)) = roughSet n := by
    unfold initial
    apply filter_eq_self.mpr
    intro m _
    exact (Nat.sub_le n m).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have h := aux (Nat.log 2 n)
  rw [eq] at h
  exact h

/-- Equivalent endpoint-uniform problem using only counts of residue holes. -/
theorem divergence_iff (b : Bool) :
    RoughDiverges b ↔ ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, C < score n := by
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h (C+2)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨A,hA⟩ := greedy_exists b n
    have h' : C + 2 < forcedWeight n := hN n hn A hA
    linarith [(sandwich n).2]
  · intro h C
    obtain ⟨N,hN⟩ := h (2*C)
    refine ⟨N, fun n hn _ _ => ?_⟩
    change C < forcedWeight n
    linarith [hN n hn, (sandwich n).1]

end Erdos460.ResidueBands
#print axioms Erdos460.ResidueBands.excluded
#print axioms Erdos460.ResidueBands.exact_band
#print axioms Erdos460.ResidueBands.sandwich
#print axioms Erdos460.ResidueBands.divergence_iff
