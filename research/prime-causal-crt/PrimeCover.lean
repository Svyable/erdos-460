import Prefix
import SpacingBudget

namespace PrimeCausalCRT

open PrimeCapacity ChronologicalCover CausalCut

/-- Every actual rejection in an increasing anchored greedy scan has a
PRIME witness owned by a STRICTLY EARLIER selected offset. The owner is
unique for that prime and the prime is bounded by the actual owner gap.
This combines chronological causality with atomic decomposition. -/
theorem anchored_atomic_witness (n b : Nat)
    (hb0 : 0 < b) (hbn : b < n) :
    b ∈ Anchored n ∨
    ∃ c ∈ Anchored n, c < b ∧
      ∃ p : Nat, Atomic p ∧ p ∣ n-b ∧ p ∣ n-c ∧
        p ≤ b-c ∧
        (∀ d ∈ Anchored n, p ∣ n-d → d = c) := by
  have hb : b ∈ (List.range n |>.drop 1) :=
    positive_mem_candidates n b hb0 hbn
  rcases anchored_earlier_cover n b hb with hsel |
      ⟨c,hc,hcb,g,hg,hgb,hgc⟩
  · exact Or.inl hsel
  · obtain ⟨p,hp,hpg,hp_le_g⟩ := atomic_factor_exists g hg
    have hpb : p ∣ n-b := Nat.dvd_trans hpg hgb
    have hpc : p ∣ n-c := Nat.dvd_trans hpg hgc
    have hgap := blocking_prime_divides_gap n c b p
      hcb hbn hpc hpb
    have hsmall : p ≤ b-c :=
      Nat.le_of_dvd (by omega : 0 < b-c) hgap
    have hunique : ∀ d ∈ Anchored n, p ∣ n-d → d=c := by
      intro d hd hpd
      exact unique_divisor n _ (scan_compatible n [0]
        (List.range n |>.drop 1) (by simp [Compatible]))
        p hp.1 d hd c hc hpd hpc
    exact Or.inr ⟨c,hc,hcb,p,hp,hpb,hpc,hsmall,hunique⟩

/-- Negative version: every rejected offset has a small atomic
blocker, with one unique owner. No artificial prime allocation
and no assumption about average density. -/
theorem rejected_atomic_owner (n b : Nat)
    (hb0 : 0 < b) (hbn : b < n)
    (hnot : b ∉ Anchored n) :
    ∃ c ∈ Anchored n, c < b ∧
      ∃ p : Nat, Atomic p ∧ p ∣ n-b ∧ p ∣ n-c ∧
        p ≤ b-c ∧
        (∀ d ∈ Anchored n, p ∣ n-d → d = c) := by
  rcases anchored_atomic_witness n b hb0 hbn with hsel | howner
  · exact False.elim (hnot hsel)
  · exact howner

/-- A rejection whose atomic blocker does not divide n has a
necessarily POSITIVE selected owner. In particular, no rejected
candidate can be assigned to an arbitrary future owner. -/
theorem positive_atomic_owner_of_unanchored_blocker
    (n b _p : Nat)
    (hb0 : 0 < b) (hbn : b < n)
    (hnot : b ∉ Anchored n)
    (hunique_small : ∀ q : Nat, Atomic q → q ∣ n-b →
      q ≤ b → ¬ q ∣ n) :
    ∃ c ∈ Anchored n, 0 < c ∧ c < b ∧
      ∃ q : Nat, Atomic q ∧ q ∣ n-b ∧ q ∣ n-c ∧ q ≤ b-c := by
  obtain ⟨c,hc,hcb,q,hq,hqb,hqc,hgap,_⟩ :=
    rejected_atomic_owner n b hb0 hbn hnot
  have hq_not_n : ¬ q ∣ n :=
    hunique_small q hq hqb (Nat.le_trans hgap (Nat.sub_le b c))
  have hcpos : 0 < c := by
    by_cases hz : c=0
    · subst c
      exact False.elim (hq_not_n (by simpa using hqc))
    · omega
  exact ⟨c,hc,hcpos,hcb,q,hq,hqb,hqc,hgap⟩

#print axioms anchored_atomic_witness
#print axioms rejected_atomic_owner
#print axioms positive_atomic_owner_of_unanchored_blocker

end PrimeCausalCRT
