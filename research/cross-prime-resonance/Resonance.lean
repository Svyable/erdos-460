import PrimeCover
import Periodic

namespace PrimeResonance

open PrimeCapacity PrimeCausalCRT ChronologicalCover CausalCut

/-- First positive residue of a prime factor of n-r. -/
def FirstHit (n p r : Nat) : Prop :=
  Atomic p ∧ 0 < r ∧ r < p ∧ r < n ∧ n % p = r

/-- At the first positive residue r=n mod p, factor p cannot
have a selected owner in the earlier prefix c<r. -/
theorem first_hit_p_unowned
    (n p r : Nat) (h : FirstHit n p r) :
    ∀ c : Nat, c < r → ¬ p ∣ n-c := by
  intro c hc hpdiv
  have hn : c < n := by
    exact Nat.lt_trans hc h.2.2.2.1
  have hm := residue_excludes_early_owner n c p (r-1) hn hpdiv
    (by rw [h.2.2.2.2]; omega)
  omega

/-- Exact descent-or-acquisition dichotomy at the *same* n:
if the first positive p-residue r is not accepted, some EARLIER
accepted owner c<r blocks it using an atomic q<r<p.
The prime p is still unowned: rejection consumes a DIFFERENT
lower factor, imposing an arithmetic debt. -/
theorem first_hit_accept_or_descend
    (n p r : Nat) (h : FirstHit n p r) :
    r ∈ Anchored n ∨
      ∃ c ∈ Anchored n, c < r ∧
      ∃ q : Nat, Atomic q ∧ q ≤ r ∧ q < p ∧
        q ∣ n-r ∧ q ∣ n-c ∧
        (∀ d ∈ Anchored n, q ∣ n-d → d=c) := by
  rcases anchored_atomic_witness n r h.2.1 h.2.2.2.1 with hs |
    ⟨c,hc,hc_lt,q,hq,hqr,hqc,hgap,hunique⟩
  · exact Or.inl hs
  · right
    have hq_le_r : q ≤ r := Nat.le_trans hgap (Nat.sub_le r c)
    have hq_lt_p : q < p := Nat.lt_of_le_of_lt hq_le_r h.2.2.1
    exact ⟨c,hc,hc_lt,q,hq,hq_le_r,hq_lt_p,hqr,hqc,hunique⟩

/-- If the first positive p-hit is coprime to the anchor n,
its rejection can NEVER be attributed to offset zero. The
dependency descends STRICTLY in prime size q<r<p. -/
theorem first_hit_coprime_descends_strictly
    (n p r : Nat) (h : FirstHit n p r)
    (hanchor : Nat.Coprime r n)
    (hreject : r ∉ Anchored n) :
    ∃ c ∈ Anchored n, 0 < c ∧ c < r ∧
      ∃ q : Nat, Atomic q ∧ q < r ∧ q < p ∧
        q ∣ n-r ∧ q ∣ n-c := by
  rcases first_hit_accept_or_descend n p r h with hsel |
      ⟨c,hc,hcr,q,hq,hqle,hqp,hqr,hqc,_⟩
  · exact False.elim (hreject hsel)
  · have hcpos : 0 < c := by
      by_cases hc0 : c = 0
      · subst c
        have hqn : q ∣ n := by simpa using hqc
        have hqr' : q ∣ r := by
          have hdiv := Nat.dvd_sub hqn hqr
          have heq : n-(n-r) = r := by
            have hrn : r < n := h.2.2.2.1
            omega
          simpa only [heq] using hdiv
        have hcopr : q ∣ Nat.gcd r n := Nat.dvd_gcd hqr' hqn
        rw [hanchor] at hcopr
        have hqle : q ≤ 1 := Nat.le_of_dvd (by decide) hcopr
        exact False.elim (by have := hq.1; omega)
      · omega
    have hq_lt_r : q < r := by
      have hg := blocking_prime_divides_gap n c r q hcr h.2.2.2.1 hqc hqr
      have hsmall : q ≤ r-c := Nat.le_of_dvd (by omega) hg
      omega
    exact ⟨c,hc,hcpos,hcr,q,hq,hq_lt_r,hqp,hqr,hqc⟩

/-- The anchor-exception is real: n=8, p=3, first hit r=2.
Factor 2 can be claimed by the initial offset 0; the smaller
blocker conclusion q<r would be false. -/
theorem first_hit_anchor_exception :
    FirstHit 8 3 2 ∧ 2 ∉ Anchored 8 := by
  constructor
  · refine ⟨?_, by decide, by decide, by decide, by decide⟩
    refine ⟨by decide, ?_⟩
    intro g hg hdiv
    have hle := Nat.le_of_dvd (by decide : 0 < 3) hdiv
    by_cases h3 : g = 3
    · exact h3
    · have h2 : g = 2 := by omega
      subst g
      exact False.elim ((by decide : ¬(2:Nat) ∣ 3) hdiv)
  · decide

/-- For a candidate offset in a p-arithmetic progression, two
collisions with the SAME distinct prime q require their indices
to differ by a multiple of q. This turns a bogus independent
prime assignment into one exact congruence constraint at n. -/
theorem cross_prime_index_spacing
    (n r p q i j : Nat)
    (hij : i < j)
    (hbound : r+j*p < n)
    (hcop : Nat.Coprime q p)
    (hqi : q ∣ n-(r+i*p))
    (hqj : q ∣ n-(r+j*p)) :
    q ∣ j-i := by
  have hmul : (r+j*p)-(r+i*p) = (j-i)*p := by
    have hle : i*p ≤ j*p := Nat.mul_le_mul_right p (by omega)
    have hdiff : (r+j*p)-(r+i*p) = j*p-i*p := by omega
    rw [hdiff, Nat.sub_mul]
  have hgap : q ∣ (r+j*p)-(r+i*p) :=
    Nat.dvd_sub hqi hqj |> fun hd => by
      -- The first translate n-(r+i*p) is larger than the second,
      -- so its difference is the positive index gap.
      have heq :
          (n-(r+i*p))-(n-(r+j*p)) =
             (r+j*p)-(r+i*p) := by omega
      simpa only [heq] using hd
  have hpro : q ∣ (j-i)*p := by simpa only [hmul] using hgap
  exact hcop.dvd_of_dvd_mul_right hpro

/-- A single blocker q coprime to the progression step p cannot
cover two p-hits whose index difference is strictly less than q.
This is the Jacobsthal-like *cross-prime* spacing mechanism. -/
theorem cross_prime_no_two_short_hits
    (n r p q i j : Nat)
    (hij : i < j) (hshort : j-i < q)
    (hbound : r+j*p < n)
    (hcop : Nat.Coprime q p)
    (hqi : q ∣ n-(r+i*p))
    (hqj : q ∣ n-(r+j*p)) : False := by
  have hdiv := cross_prime_index_spacing
    n r p q i j hij hbound hcop hqi hqj
  have hsize : q ≤ j-i :=
    Nat.le_of_dvd (by omega) hdiv
  omega

#print axioms first_hit_p_unowned
#print axioms first_hit_accept_or_descend
#print axioms first_hit_coprime_descends_strictly
#print axioms first_hit_anchor_exception
#print axioms cross_prime_index_spacing
#print axioms cross_prime_no_two_short_hits

end PrimeResonance
