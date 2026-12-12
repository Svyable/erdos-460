import EscapeBand
import PrefixCost
import Rational

namespace PrimeCausalCRT

open CausalCut ChronologicalCover PrimeCapacity

/-- No duplicate owner offsets arise from a scan of disjoint,
duplicate-free candidate lists, regardless of which candidates
are accepted. This is necessary before charging a set of primes
additively, rather than counting an offset several times. -/
theorem greedy_scan_nodup (n : Nat) (used todo : List Nat)
    (hused : used.Nodup) (htodo : todo.Nodup)
    (hdisj : ∀ a ∈ used, ∀ b ∈ todo, a ≠ b) :
    (CausalCut.scan n used todo).Nodup := by
  induction todo generalizing used with
  | nil => exact hused
  | cons b bs ih =>
    have hh := List.nodup_cons.mp htodo
    simp only [CausalCut.scan]
    split
    · apply ih (b::used)
      · apply List.nodup_cons.mpr
        constructor
        · intro hb
          exact (hdisj b hb b (by simp)) rfl
        · exact hused
      · exact hh.2
      · intro a ha c hc
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact fun heq => hh.1 (heq ▸ hc)
        · exact hdisj a ha c (by simp [hc])
    · exact ih used hused hh.2
        (fun a ha c hc => hdisj a ha c (by simp [hc]))

/-- The real strict anchored greedy sequence contains each
offset at most once. -/
theorem anchored_nodup (n : Nat) : (Anchored n).Nodup := by
  apply greedy_scan_nodup n [0] ((List.range n).drop 1)
    (by simp)
    (List.Nodup.sublist (List.drop_sublist 1 (List.range n))
      List.nodup_range)
  intro a ha b hb
  have ha0 : a = 0 := by simpa using ha
  subst a
  cases n with
  | zero => simp at hb
  | succ k =>
    rw [List.range_succ_eq_map] at hb
    simp at hb
    omega

/-- The sum of natural-number weights is invariant under
permuting a list. -/
private theorem sum_perm_nat {xs ys : List Nat}
    (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    simp only [List.sum_cons]
    rw [ih]
  | swap x y l =>
    simp only [List.sum_cons]
    omega
  | trans h₁ h₂ ih₁ ih₂ =>
    exact ih₁.trans ih₂

/-- Cost of a list is exactly the cost of one chosen element plus
the remainder, using only a genuine membership witness. -/
private theorem scaledWeight_erase (K a : Nat) (ys : List Nat)
    (ha : a ∈ ys) :
    CausalCut.scaledWeight K ys =
      (if a = 0 then 0 else K/a) +
        CausalCut.scaledWeight K (ys.erase a) := by
  have hp := List.perm_cons_erase ha
  have hs := sum_perm_nat
    (hp.map (fun c : Nat => if c = 0 then 0 else K/c))
  simpa [CausalCut.scaledWeight, List.map_cons, List.sum_cons] using hs

/-- Global aggregate monotonicity for distinct accepted offsets.
This bridges a NUMERICAL set of forced primes to the exact
integer-scaled greedy weight, without assuming order agreement
or double-counting selected offsets. -/
theorem nodup_subset_scaledWeight (K : Nat)
    (xs ys : List Nat) (hxs : xs.Nodup) (hys : ys.Nodup)
    (hsub : ∀ x ∈ xs, x ∈ ys) :
    CausalCut.scaledWeight K xs ≤
      CausalCut.scaledWeight K ys := by
  induction xs generalizing ys with
  | nil =>
    simp [CausalCut.scaledWeight]
  | cons a as ih =>
    have hh := List.nodup_cons.mp hxs
    have ha : a ∈ ys := hsub a (by simp)
    have htail : ∀ x ∈ as, x ∈ ys.erase a := by
      intro x hx
      apply (List.mem_erase_of_ne ?_).mpr (hsub x (by simp [hx]))
      intro hxa
      subst x
      exact hh.1 hx
    have hrec := ih (ys.erase a) hh.2
      (List.Nodup.erase a hys) htail
    have heq := scaledWeight_erase K a ys ha
    simp only [CausalCut.scaledWeight, List.map_cons,
      List.sum_cons] at *
    omega

/-- Every eligible prime in a first-escape band supplies its full
reciprocal-floor weight to the SAME endpoint's actual greedy sum.
This is a fully aggregate statement, stronger than bounding each
forced prime separately. -/
theorem first_escape_band_scaled_mass
    (n p K : Nat) (qs : List Nat)
    (_hp : Atomic p) (hp3 : 3 ≤ p)
    (hn : 2*p ≤ n)
    (hsmaller : ∀ r : Nat, Atomic r → r < p → r ∣ n)
    (hqs : qs.Nodup)
    (hchoices : ∀ q ∈ qs,
      Atomic q ∧ p ≤ q ∧ q < 2*p ∧ ¬ q ∣ n) :
    (qs.map (fun q => if q=0 then 0 else K/q)).sum ≤
      CausalCut.scaledWeight K (CausalCut.Anchored n) := by
  apply nodup_subset_scaledWeight K qs (CausalCut.Anchored n)
    hqs (anchored_nodup n)
  intro q hq
  obtain ⟨hprime,hpq,hqp,hnq⟩ := hchoices q hq
  exact first_escape_atomic_band n p q _hp hp3 hprime hpq
    hqp hn hsmaller hnq

/-- Rational-weight version: an arbitrary distinct list of
eligible first-escape primes contributes simultaneously to the
actual anchored reciprocal weight, after exact floor scaling.
This makes explicit the remaining number-theoretic supply step
rather than pretending that finite prefix periodicity implies it. -/
theorem first_escape_band_rational_mass
    (n p K : Nat) (qs : List Nat)
    (hp : Atomic p) (hp3 : 3 ≤ p)
    (hn : 2*p ≤ n)
    (hsmaller : ∀ r : Nat, Atomic r → r < p → r ∣ n)
    (hqs : qs.Nodup)
    (hchoices : ∀ q ∈ qs,
      Atomic q ∧ p ≤ q ∧ q < 2*p ∧ ¬ q ∣ n) :
    (((qs.map (fun q => if q=0 then 0 else K/q)).sum : Nat) : Rat) ≤
      (K : Rat) * CausalCut.weight (CausalCut.Anchored n) := by
  have hn := first_escape_band_scaled_mass n p K qs
    hp hp3 hn hsmaller hqs hchoices
  have hcast := Rat.natCast_le_natCast.mpr hn
  exact Rat.le_trans hcast
    (CausalCut.scaledWeight_le_rat_weight K (CausalCut.Anchored n))

#print axioms first_escape_band_rational_mass

#print axioms greedy_scan_nodup
#print axioms anchored_nodup
#print axioms nodup_subset_scaledWeight
#print axioms first_escape_band_scaled_mass

end PrimeCausalCRT
