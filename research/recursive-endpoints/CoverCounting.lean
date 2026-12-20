import Lean
namespace Erdos460.CoverCounting

def shiftHits (d H n : Nat) : Prop :=
  ∃ x : Nat, 0 < x ∧ d ∣ x ∧ x ≤ n + H ∧ n ≤ x + H

def witnessList (d H N : Nat) : List Nat :=
  (List.range ((N + H) / d)).flatMap fun i =>
    (List.range (2 * H + 1)).map fun e => d * (i + 1) + e - H

theorem mem_witnessList {d H N n : Nat} (hd : 0 < d) (hn : n ≤ N)
    (hit : shiftHits d H n) : n ∈ witnessList d H N := by
  obtain ⟨x, hx, ⟨k, rfl⟩, h₁, h₂⟩ := hit
  have hk : 0 < k := by
    cases k with
    | zero => simp at hx
    | succ k => exact Nat.zero_lt_succ k
  have hkd : k ≤ (N + H) / d :=
    (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm]; omega)
  let e : Nat := n + H - d * k
  have he : e < 2 * H + 1 := by dsimp [e]; omega
  apply List.mem_flatMap.mpr
  refine ⟨k - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨e, List.mem_range.mpr he, ?_⟩⟩
  rw [show k - 1 + 1 = k by omega]
  dsimp [e]
  omega

private theorem sum_const_map (l : List Nat) (a : Nat) :
    (l.map (fun _ => a)).sum = l.length * a := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [Nat.add_mul, Nat.add_comm, ih]

theorem length_witnessList (d H N : Nat) :
    (witnessList d H N).length = (N + H) / d * (2 * H + 1) := by
  simp [witnessList, List.length_flatMap, sum_const_map]

def coverList (sources : List (Nat × Nat)) (N : Nat) : List Nat :=
  sources.flatMap fun (d, H) => witnessList d H N

theorem union_sound {sources : List (Nat × Nat)} {N n : Nat}
    (hn : n ≤ N) (hit : ∃ d H, (d, H) ∈ sources ∧ 0 < d ∧ shiftHits d H n) :
    n ∈ coverList sources N := by
  obtain ⟨d, H, hmem, hd, hit⟩ := hit
  exact List.mem_flatMap.mpr ⟨(d,H), hmem, mem_witnessList hd hn hit⟩

theorem length_witnessList_twice {d H N : Nat} (hsmall : 2*H ≤ d) :
    (witnessList d H N).length ≤ (2*N)/d * (2*H+1) := by
  rw [length_witnessList]
  apply Nat.mul_le_mul_right
  by_cases h : H ≤ N
  · exact Nat.div_le_div_right (by omega)
  · have h' : N + H < d := by omega
    rw [Nat.div_eq_of_lt h']
    exact Nat.zero_le _

theorem union_length_twice {sources : List (Nat × Nat)} (N : Nat)
    (hsmall : ∀ d H, (d,H) ∈ sources → 2*H ≤ d) :
    (coverList sources N).length ≤
      (sources.map fun (d,H) => (2*N)/d * (2*H+1)).sum := by
  induction sources with
  | nil => simp [coverList]
  | cons s ss ih =>
    rcases s with ⟨d,H⟩
    have hhead := length_witnessList_twice (N := N)
      (hsmall d H (List.mem_cons_self ..))
    have htail := ih (fun dd HH hh => hsmall dd HH (List.mem_cons_of_mem _ hh))
    simpa only [coverList, List.flatMap_cons, List.length_append, List.map_cons,
      List.sum_cons] using Nat.add_le_add hhead htail

/-- A distinct list of covered endpoints fits inside the counted witness list. -/
theorem covered_count {sources : List (Nat × Nat)} {N : Nat} {ns : List Nat}
    (hsmall : ∀ d H, (d,H) ∈ sources → 2*H ≤ d) (nd : ns.Nodup)
    (h : ∀ n ∈ ns, n ≤ N ∧ ∃ d H, (d,H) ∈ sources ∧ 0 < d ∧ shiftHits d H n) :
    ns.length ≤ (sources.map fun (d,H) => (2*N)/d * (2*H+1)).sum := by
  have sub : ns ⊆ coverList sources N := fun {n} hn =>
    union_sound (h n hn).1 (h n hn).2
  exact Nat.le_trans (nd.length_le_of_subset sub) (union_length_twice N hsmall)

end Erdos460.CoverCounting
#print axioms Erdos460.CoverCounting.mem_witnessList
#print axioms Erdos460.CoverCounting.length_witnessList
#print axioms Erdos460.CoverCounting.union_sound
#print axioms Erdos460.CoverCounting.length_witnessList_twice
#print axioms Erdos460.CoverCounting.union_length_twice
#print axioms Erdos460.CoverCounting.covered_count
