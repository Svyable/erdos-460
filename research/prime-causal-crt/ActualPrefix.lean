import Periodic

namespace PrimeCausalCRT

open CausalCut ChronologicalCover

/-- The actual first D candidates in a full strict anchored scan
are precisely 1,...,D whenever D<n. -/
theorem take_strict_candidates (n D : Nat) (hD : D < n) :
    ((List.range n).drop 1).take D =
      (List.range (D+1)).drop 1 := by
  rw [List.take_drop, List.take_range]
  have hm : min (1+D) n = 1+D := Nat.min_eq_left (by omega)
  rw [hm]
  simp only [Nat.add_comm 1 D]

/-- The remainder of the candidate list after the first D
positive offsets contains only offsets STRICTLY GREATER than D. -/
theorem late_strict_candidates (n D b : Nat)
    (hb : b ∈ (((List.range n).drop 1).drop D)) :
    D < b := by
  rw [List.drop_drop] at hb
  simp only [List.range_eq_range', List.drop_range',
    List.mem_range'] at hb
  obtain ⟨i,hi,hval⟩ := hb
  omega

/-- First-D prefix membership in the FINAL anchored greedy set
equals membership in the exact first-D scan. Later greedy decisions
cannot revoke earlier selections or introduce a candidate <=D. -/
theorem actual_anchored_prefix_membership
    (n D b : Nat) (hD : D < n) (hbD : b ≤ D) :
    b ∈ CausalCut.Anchored n ↔
      b ∈ CausalCut.scan n [0] (List.range (D+1) |>.drop 1) := by
  let cand := (List.range n).drop 1
  let first := cand.take D
  let later := cand.drop D
  have hfirst : first = (List.range (D+1)).drop 1 :=
    take_strict_candidates n D hD
  have hsplit : CausalCut.Anchored n =
      CausalCut.scan n (CausalCut.scan n [0] first) later := by
    unfold CausalCut.Anchored
    change CausalCut.scan n [0] cand = _
    have hdecomp : first ++ later = cand := List.take_append_drop D cand
    calc
      CausalCut.scan n [0] cand =
        CausalCut.scan n [0] (first ++ later) := by rw [hdecomp]
      _ = CausalCut.scan n (CausalCut.scan n [0] first) later :=
        CausalCut.scan_append n [0] first later
  constructor
  · intro h
    rw [hsplit] at h
    have hsource := CausalCut.scan_subset n
      (CausalCut.scan n [0] first) later b h
    rcases hsource with hprefix | htail
    · simpa only [hfirst] using hprefix
    · have hgt : D < b := late_strict_candidates n D b htail
      omega
  · intro h
    have hprefix : b ∈ CausalCut.scan n [0] first := by
      simpa only [hfirst] using h
    rw [hsplit]
    exact CausalCut.scan_preserves n
      (CausalCut.scan n [0] first) later b hprefix

/-- FINAL FORM: the actual anchored greedy indicators for every
positive offset <=D are identical at n and n+M whenever
P(D)|M and n>D. This is stronger than congruence compatibility:
it preserves acceptance and rejection decisions of the full scan,
while making NO claim about the unexamined tail. -/
theorem actual_anchored_prefix_periodicity
    (n D M b : Nat) (hD : D < n)
    (hm : CausalCut.primorial D ∣ M)
    (hbD : b ≤ D) :
    b ∈ CausalCut.Anchored n ↔
      b ∈ CausalCut.Anchored (n+M) := by
  rw [actual_anchored_prefix_membership n D b hD hbD]
  rw [actual_anchored_prefix_membership (n+M) D b (by omega) hbD]
  rw [anchored_prefix_replay n D M hD hm]

#print axioms take_strict_candidates
#print axioms late_strict_candidates
#print axioms actual_anchored_prefix_membership
#print axioms actual_anchored_prefix_periodicity

end PrimeCausalCRT
