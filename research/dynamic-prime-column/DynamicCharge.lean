import Residue
import Middle

namespace DynamicPrimeColumn

open PrimeCapacity PrimeCausalCRT PrimeResonance ChronologicalCover CausalCut

/-- Every rejected p-hit has a genuinely earlier owner of a DISTINCT
atomic prime q, provided ALL earlier p-hits are rejected.
The old static BlockerComplete axiom is not needed here. -/
theorem rejected_hit_owns_offprime
    (n p r L i : Nat) (hp : Atomic p)
    (hr : r=n%p) (hpos : 0<r)
    (hwithin : ∀ j < L, r+j*p < n)
    (hnone : ∀ j < L, r+j*p ∉ Anchored n)
    (hi : i<L) :
    ∃ c ∈ Anchored n, c < r+i*p ∧
      ∃ q : Nat, Atomic q ∧ q ≠ p ∧
        q ∣ n-(r+i*p) ∧ q ∣ n-c := by
  have hbn := hwithin i hi
  have hpb : 0 < r+i*p := by omega
  obtain ⟨c,hc,hcb,q,hq,hqb,hqc,_,_⟩ :=
    rejected_atomic_owner n (r+i*p) hpb hbn (hnone i hi)
  have hbi_lt : r+i*p < r+L*p := by
    have hm : i*p < L*p :=
      Nat.mul_lt_mul_of_pos_right hi (by have := hp.1; omega)
    omega
  have hnot : ¬ p ∣ n-c :=
    no_p_owner_before_unselected_hits n p r L (by have := hp.1; omega) hr
      hwithin hnone c hc (by omega)
  have hne : q ≠ p := by
    intro hz
    subst q
    exact hnot hqc
  exact ⟨c,hc,hcb,q,hq,hne,hqb,hqc⟩

/-- Arithmetic roughness OFF the acquired factor p:
no different prime q<L divides any candidate translate,
and no different prime is initially owned by the anchor.
This explicitly distinguishes arithmetic certificates from
synthetic greedy histories. -/
def OffPrimeRough (n r p L : Nat) : Prop :=
  ∀ i < L, ∀ q : Nat,
    Atomic q → q≠p → q ∣ n-(r+i*p) →
    L ≤ q ∧ ¬ q ∣ n

/-- Complete greedy-cover supply is derived from TRUE REJECTION,
not an externally asserted list of blocker primes.
This is the key dynamic replacement of BlockerComplete. -/
theorem rejected_hit_dynamic_offprime
    (n p r L i : Nat) (hp : Atomic p)
    (hr : r=n%p) (hpos : 0<r)
    (hwithin : ∀ j < L, r+j*p<n)
    (hnone : ∀ j < L, r+j*p∉Anchored n)
    (hrough : OffPrimeRough n r p L)
    (hi : i<L) :
    ∃ c ∈ Anchored n, 0<c ∧ c<r+i*p ∧
      ∃ q : Nat, Atomic q ∧ q≠p ∧ L≤q ∧
        q ∣ n-(r+i*p) ∧ q ∣ n-c := by
  obtain ⟨c,hc,hcb,q,hq,hqp,hqb,hqc⟩ :=
    rejected_hit_owns_offprime n p r L i hp hr hpos
      hwithin hnone hi
  obtain ⟨hqL,hqnot⟩ := hrough i hi q hq hqp hqb
  have hcpos : 0<c := by
    by_cases hzero : c=0
    · subst c
      exact False.elim (hqnot (by simpa using hqc))
    · omega
  exact ⟨c,hc,hcpos,hcb,q,hq,hqp,hqL,hqb,hqc⟩

#print axioms rejected_hit_owns_offprime
#print axioms rejected_hit_dynamic_offprime

end DynamicPrimeColumn
