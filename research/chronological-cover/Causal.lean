import Cut

namespace ChronologicalCover

/-- Greedy causality, not mere feasibility: a rejected candidate
has a genuine FINAL selected blocker strictly EARLIER than it.
No selected owner introduced in the future may be billed retroactively. -/
theorem ordered_scan_cover (n : Nat) (used todo : List Nat)
    (hord : todo.Pairwise (· < ·))
    (hbefore : ∀ c ∈ used, ∀ b ∈ todo, c < b)
    (hbound : ∀ b ∈ todo, b < n) :
    ∀ b ∈ todo, b ∈ CausalCut.scan n used todo ∨
      ∃ c ∈ CausalCut.scan n used todo,
        c < b ∧ ∃ g : Nat, 2 ≤ g ∧ g ∣ n-b ∧ g ∣ n-c := by
  induction todo generalizing used with
  | nil => simp
  | cons a tail ih =>
    intro b hb
    have hp := List.pairwise_cons.mp hord
    have ha := hbound a (by simp)
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · by_cases hf : CausalCut.Fresh n b used
      · left
        have ht : used.all (fun c => decide (Nat.Coprime (n-b) (n-c))) = true := by
          simpa only [CausalCut.Fresh, List.all_eq_true, decide_eq_true_eq] using hf
        simp only [CausalCut.scan, ht]
        exact CausalCut.scan_preserves n (b::used) tail b (by simp)
      · right
        obtain ⟨c,hc,g,hg,hd,he,hfinal⟩ :=
          CausalCut.scan_rejection n used tail b ha hf
        exact ⟨c,hfinal,hbefore c hc b (by simp),g,hg,hd,he⟩
    · simp only [CausalCut.scan]
      split
      · exact ih (a::used) hp.2
          (by
            intro c hc d hd
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc
            · exact hp.1 d hd
            · exact hbefore c hc d (by simp [hd]))
          (fun d hd => hbound d (by simp [hd])) b hb
      · exact ih used hp.2
          (fun c hc d hd => hbefore c hc d (by simp [hd]))
          (fun d hd => hbound d (by simp [hd])) b hb

/-- The exact strict anchored greedy sequence has a chronological
certificate at EVERY positive input offset b<n. -/
theorem anchored_earlier_cover (n b : Nat)
    (hb : b ∈ (List.range n |>.drop 1)) :
    b ∈ CausalCut.Anchored n ∨
      ∃ c ∈ CausalCut.Anchored n,
        c < b ∧ ∃ g : Nat, 2 ≤ g ∧ g ∣ n-b ∧ g ∣ n-c := by
  apply ordered_scan_cover n [0] _
      (List.pairwise_lt_range).drop
      (by
        intro c hc d hd
        have hc0 : c=0 := by simpa using hc
        subst c
        cases n with
        | zero => simp at hd
        | succ k =>
          rw [List.range_succ_eq_map] at hd
          simp at hd
          omega)
      (fun d hd => List.mem_range.mp (List.mem_of_mem_drop hd))
      b hb

#print axioms ordered_scan_cover
#print axioms anchored_earlier_cover
end ChronologicalCover
