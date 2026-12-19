module
public import ProblemSpec
public import EndpointPacket

@[expose] public section

/-! Connect the executable endpoint instrument to the repository's rough sum.
The strict bound is for an actual endpoint, not an eventual uniform estimate. -/

namespace Erdos460.EndpointPacket
open scoped BigOperators

theorem survives_iff_translated_rough {n d : ℕ} (hd : 0 < d) (hdn : d < n) :
    survives n d ↔ n - d ∈ roughSet n := by
  have hback : n - (n - d) = d := by omega
  unfold roughSet
  simp only [Finset.mem_filter, Finset.mem_Ico, hback]
  constructor
  · intro hs
    refine ⟨⟨by omega, by omega⟩, Or.inr ?_⟩
    intro p hp hpd
    by_contra! hle
    exact hs.2.2 p hp.two_le hle hpd
  · rintro ⟨_, hrough⟩
    refine ⟨hd, hdn, ?_⟩
    intro q hq hqd hdiv
    rcases hrough with h | h
    · have hone : q ∣ 1 := h ▸ hdiv
      have := Nat.dvd_one.mp hone
      omega
    · have hp : q.minFac.Prime := Nat.minFac_prime (by omega)
      have hpd : q.minFac ∣ q := Nat.minFac_dvd q
      have hle : q.minFac ≤ q := Nat.minFac_le (by omega)
      exact (not_lt_of_ge (hle.trans hqd)) (h _ hp (hpd.trans hdiv))

theorem mem_verifiedRows_iff_translated_rough {n d : ℕ} :
    d ∈ verifiedRows n ↔ 0 < d ∧ d < n ∧ n - d ∈ roughSet n := by
  simp only [verifiedRows, List.mem_filter, List.mem_range, checkRow_iff]
  constructor
  · rintro ⟨_, hs⟩
    exact ⟨hs.1, hs.2.1, (survives_iff_translated_rough hs.1 hs.2.1).mp hs⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, (survives_iff_translated_rough h1 h2).mpr h3⟩

theorem mass_cast (rows : List ℕ) :
    (mass rows : ℝ) = (rows.map fun d : ℕ => (1 : ℝ) / d).sum := by
  induction rows with
  | nil => simp [mass]
  | cons d rows ih =>
    change ((Rat.divInt 1 (d : ℤ) + mass rows : ℚ) : ℝ) =
      (1 : ℝ) / d + (rows.map fun d : ℕ => (1 : ℝ) / d).sum
    rw [Rat.cast_add, ih, Rat.cast_divInt, Int.cast_one, Int.cast_natCast]

private theorem sum_list_nodup {rows : List ℕ} (h : rows.Nodup) :
    (rows.map fun d : ℕ => (1 : ℝ) / d).sum = ∑ d ∈ rows.toFinset, (1 : ℝ) / d := by
  classical
  induction rows with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := List.nodup_cons.mp h
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (show d ∉ ds.toFinset by simpa using hd), ih hs]

/-- The verifier's canonical list and the problem's finite sum have the same mass. -/
theorem verifiedMass_eq_weight (n : ℕ) :
    (mass (verifiedRows n) : ℝ) = weight n (roughSet n) := by
  classical
  let xs := verifiedRows n
  have hx : xs.Nodup := List.nodup_range.filter _
  have hsum : (mass xs : ℝ) = ∑ d ∈ xs.toFinset, (1 : ℝ) / d := by
    rw [mass_cast, sum_list_nodup hx]
  change (mass xs : ℝ) = _
  rw [hsum]
  unfold weight
  have hbij : (∑ d ∈ xs.toFinset, (1 : ℝ) / d) = ∑ m ∈ roughSet n, (1 : ℝ) / ((n - m : ℕ) : ℝ) := by
    refine Finset.sum_nbij' (fun d => n - d) (fun m => n - m) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      exact (mem_verifiedRows_iff_translated_rough.mp (List.mem_toFinset.mp hd)).2.2
    · intro m hm
      have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
      exact List.mem_toFinset.mpr (mem_verifiedRows_iff_translated_rough.mpr
        ⟨by omega, by omega, by rwa [show n - (n - m) = m by omega]⟩)
    · intro d hd
      have hh := (mem_verifiedRows_iff_translated_rough.mp (List.mem_toFinset.mp hd)).2.1
      omega
    · intro m hm
      have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
      omega
    · intro d hd
      have hh := (mem_verifiedRows_iff_translated_rough.mp (List.mem_toFinset.mp hd)).2.1
      rw [show n - (n - d) = d by omega]
  exact hbij

/-- A checked finite endpoint certificate gives a strict lower bound in the actual model. -/
theorem checkSmallPacket_lt_weight {n : ℕ} {rows : List ℕ} {t : ℚ}
    (h : checkSmallPacket n rows t = true) :
    (t : ℝ) < weight n (roughSet n) := by
  rw [← verifiedMass_eq_weight]
  exact_mod_cast (smallPacket_sound h).2.2

/-- A threshold below the real rough weight always has a finite certificate. -/
theorem exists_packet_iff {n : ℕ} {t : ℚ} :
    (∃ rows, checkSmallPacket n rows t = true) ↔ (t : ℝ) < weight n (roughSet n) := by
  constructor
  · rintro ⟨rows, h⟩
    exact checkSmallPacket_lt_weight h
  · intro h
    rw [← verifiedMass_eq_weight] at h
    refine ⟨verifiedRows n, ?_⟩
    have heq : checkRowSmall n = checkRow n := funext (checkRowSmall_eq n)
    simp only [checkSmallPacket, heq, Bool.and_eq_true, List.isSublist_iff_sublist,
      List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨List.filter_sublist, ?_⟩, ?_⟩
    · intro d hd
      exact (List.mem_filter.mp hd).2
    · exact_mod_cast h

/-- To close (iii) by this instrument it is enough to supply a certificate at
every sufficiently large endpoint for each natural threshold. -/
theorem roughDiverges_of_eventual_packets (b : Bool)
    (h : ∀ T : ℕ, ∃ K : ℕ, ∀ n ≥ K, ∃ rows, checkSmallPacket n rows (T : ℚ) = true) :
    ProblemSpec.RoughDiverges b := by
  intro C
  obtain ⟨T, hT⟩ := exists_nat_gt C
  obtain ⟨K, hK⟩ := h T
  refine ⟨K, fun n hn _ _ => ?_⟩
  obtain ⟨rows, hrows⟩ := hK n hn
  exact hT.trans (by simpa [ProblemSpec.forcedWeight] using checkSmallPacket_lt_weight hrows)

/-- Exact closure gate: the packet instrument neither strengthens nor weakens
the eventual endpoint quantifier. -/
theorem roughDiverges_iff_eventual_packets (b : Bool) :
    ProblemSpec.RoughDiverges b ↔
      ∀ T : ℕ, ∃ K : ℕ, ∀ n ≥ K, ∃ rows, checkSmallPacket n rows (T : ℚ) = true := by
  refine ⟨?_, roughDiverges_of_eventual_packets b⟩
  intro h T
  obtain ⟨K, hK⟩ := h (T : ℝ)
  refine ⟨K, fun n hn => exists_packet_iff.mpr ?_⟩
  obtain ⟨A, hA⟩ := greedy_exists b n
  simpa [ProblemSpec.forcedWeight] using hK n hn A hA

theorem endpointTen : (5 : ℝ) / 4 < weight 10 (roughSet 10) := by
  have hc : checkSmallPacket 10 [1, 3] (5 / 4) = true := by
    simp only [checkSmallPacket, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    have hr : ((5 / 4 : ℚ) : ℝ) < (mass [1, 3] : ℝ) := by
      rw [mass_cast]
      norm_num
    exact_mod_cast hr
  simpa using checkSmallPacket_lt_weight hc

end Erdos460.EndpointPacket

#print axioms Erdos460.EndpointPacket.survives_iff_translated_rough
#print axioms Erdos460.EndpointPacket.mem_verifiedRows_iff_translated_rough
#print axioms Erdos460.EndpointPacket.mass_cast
#print axioms Erdos460.EndpointPacket.checkSmallPacket_lt_weight
#print axioms Erdos460.EndpointPacket.endpointTen
#print axioms Erdos460.EndpointPacket.roughDiverges_of_eventual_packets
#print axioms Erdos460.EndpointPacket.verifiedMass_eq_weight
#print axioms Erdos460.EndpointPacket.exists_packet_iff
#print axioms Erdos460.EndpointPacket.roughDiverges_iff_eventual_packets
