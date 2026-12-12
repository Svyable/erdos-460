import Resonance

namespace PrimeResonance

open PrimeCapacity PrimeCausalCRT ChronologicalCover CausalCut

/-- The exact indices of p-step offsets rejected by ONE fixed
coprime blocker q. These are real endpoint congruences, not
independent or artificially assigned residue classes. -/
def BlockedIndices (n r p q L : Nat) : List Nat :=
  (List.range L).filter (fun i => decide (q ∣ n-(r+i*p)))

/-- Every member of the executable blocker-hit list is a genuine
bounded index with its actual divisibility witness. -/
theorem mem_blocked_iff (n r p q L i : Nat) :
    i ∈ BlockedIndices n r p q L ↔
      i < L ∧ q ∣ n-(r+i*p) := by
  simp [BlockedIndices, List.mem_filter, List.mem_range]

/-- The list of hit indices is strictly increasing. -/
theorem blocked_indices_ordered (n r p q L : Nat) :
    (BlockedIndices n r p q L).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- Jacobsthal-style crossing lemma: if q and p are coprime,
then in any run of L≤q consecutive p-hit indices at most ONE
index can carry the blocker q.
This is stronger than merely knowing distinct owners cannot
own the same prime, and explicitly links two prime lattices. -/
theorem blocked_indices_at_most_one
    (n r p q L : Nat)
    (hL : L ≤ q)
    (hwithin : ∀ i : Nat, i < L → r+i*p < n)
    (hcop : Nat.Coprime q p) :
    (BlockedIndices n r p q L).length ≤ 1 := by
  let hits := BlockedIndices n r p q L
  have horder : hits.Pairwise (· < ·) :=
    blocked_indices_ordered n r p q L
  change hits.length ≤ 1
  cases hxs : hits with
  | nil =>
    simp
  | cons i tail =>
    cases htail : tail with
    | nil =>
      simp
    | cons j rest =>
      have horder' : (i::j::rest).Pairwise (· < ·) := by
        simpa only [hxs, htail] using horder
      have hij : i < j :=
        (List.pairwise_cons.mp horder').1 j (by simp)
      have hi : i < L ∧ q ∣ n-(r+i*p) :=
        (mem_blocked_iff n r p q L i).mp (by
          change i ∈ hits
          rw [hxs]
          simp)
      have hj : j < L ∧ q ∣ n-(r+j*p) :=
        (mem_blocked_iff n r p q L j).mp (by
          change j ∈ hits
          rw [hxs, htail]
          simp)
      have hdiv := cross_prime_index_spacing n r p q i j hij
        (hwithin j hj.1) hcop hi.2 hj.2
      have hsize : q ≤ j-i :=
        Nat.le_of_dvd (by omega) hdiv
      omega

/-- Falsifier of a tempting stronger statement:
a blocker can meet multiple p-hits once the index window is
LONGER than its modulus. Here q=3, p=2, n=21, r=1,
indices 1 and 4 both hit q in a length-five index window. -/
theorem blocker_can_repeat_after_period :
    2 ≤ (BlockedIndices 21 1 2 3 5).length := by
  decide

#print axioms mem_blocked_iff
#print axioms blocked_indices_ordered
#print axioms blocked_indices_at_most_one
#print axioms blocker_can_repeat_after_period

end PrimeResonance

namespace PrimeResonance

private theorem pairwise_with_right {α : Type}
    (xs : List α) (R : α → α → Prop) (P : α → Prop)
    (hpair : xs.Pairwise R)
    (hprop : ∀ x ∈ xs, P x) :
    xs.Pairwise (fun x y => R x y ∧ P y) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := List.pairwise_cons.mp hpair
    apply List.pairwise_cons.mpr
    constructor
    · intro y hy
      exact ⟨hh.1 y hy, hprop y (by simp [hy])⟩
    · exact ih hh.2 (fun y hy => hprop y (by simp [hy]))

/-- Exact Jacobsthal-type static cover obstruction:
if a finite list of primes (or coprime factors) q all satisfy
q≥L and gcd(q,p)=1, then fewer than L distinct blockers q
CANNOT cover all L consecutive p-hit indices by the congruences
q | n-(r+i*p). No probability, average, or fake independence.

No distinctness assumption on qs is needed: repetitions only
weaken the counting bound. This can be used after any valid
causal assignment to prove a forced escape index. -/
theorem coprime_blocker_cover_requires_many
    (n r p L : Nat) (qs : List Nat)
    (hwithin : ∀ i : Nat, i < L → r+i*p < n)
    (hqs : ∀ q ∈ qs, L ≤ q ∧ Nat.Coprime q p)
    (hcover : ∀ i : Nat, i < L →
      ∃ q ∈ qs, q ∣ n-(r+i*p)) :
    L ≤ qs.length := by
  classical
  let assign : Nat → Nat := fun i =>
    if hi : i < L then Classical.choose (hcover i hi) else 0
  have hspec (i : Nat) (hi : i < L) :
      assign i ∈ qs ∧ assign i ∣ n-(r+i*p) := by
    dsimp [assign]
    rw [dite_eq_left hi]
    exact Classical.choose_spec (hcover i hi)
  have hpair : (List.range L).Pairwise
      (fun i j => i < j ∧ j < L) :=
    pairwise_with_right (List.range L) (· < ·) (· < L)
      List.pairwise_lt_range
      (fun i hi => List.mem_range.mp hi)
  have hmap : ((List.range L).map assign).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    exact List.Pairwise.map assign
      (fun i j hij => by
        intro hsame
        have hi : i < L := Nat.lt_trans hij.1 hij.2
        have hj : j < L := hij.2
        have hqi := hspec i hi
        have hqj := hspec j hj
        have hq : L ≤ assign i :=
          (hqs (assign i) hqi.1).1
        have hcop : Nat.Coprime (assign i) p :=
          (hqs (assign i) hqi.1).2
        have hqjd : assign i ∣ n-(r+j*p) := by
          simpa [←hsame] using hqj.2
        have hdiv := cross_prime_index_spacing n r p
          (assign i) i j hij.1 (hwithin j hj)
          hcop hqi.2 hqjd
        have hlower : assign i ≤ j-i :=
          Nat.le_of_dvd (by omega) hdiv
        omega) hpair
  have hsub : (List.range L).map assign ⊆ qs := by
    intro q hq
    obtain ⟨i,hi,hval⟩ := List.mem_map.mp hq
    rw [←hval]
    exact (hspec i (List.mem_range.mp hi)).1
  have hle := List.Nodup.length_le_of_subset hmap hsub
  simpa only [List.length_map, List.length_range] using hle

/-- A quantitative escape certificate: if the number of q-blockers
is strictly less than L, while each q≥L is coprime to p, then
there is at least one index in the first L p-hits not divisible
by any of those q-blockers. This is the correct direction for a
Jacobsthal-type acquisition argument. -/
theorem coprime_blocker_escape
    (n r p L : Nat) (qs : List Nat)
    (hwithin : ∀ i : Nat, i < L → r+i*p < n)
    (hqs : ∀ q ∈ qs, L ≤ q ∧ Nat.Coprime q p)
    (hfew : qs.length < L) :
    ∃ i : Nat, i < L ∧
      ∀ q ∈ qs, ¬ q ∣ n-(r+i*p) := by
  apply Classical.byContradiction
  intro hno
  have hcover : ∀ i : Nat, i < L →
      ∃ q ∈ qs, q ∣ n-(r+i*p) := by
    intro i hi
    apply Classical.byContradiction
    intro hn
    apply hno
    refine ⟨i,hi,?_⟩
    intro q hq hd
    exact hn ⟨q,hq,hd⟩
  have hmany := coprime_blocker_cover_requires_many
    n r p L qs hwithin hqs hcover
  omega

#print axioms coprime_blocker_cover_requires_many
#print axioms coprime_blocker_escape
end PrimeResonance
