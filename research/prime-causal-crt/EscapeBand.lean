import ActualPrefix
import Multiple

namespace PrimeCausalCRT

open PrimeCapacity ChronologicalCover CausalCut

private theorem atomic_two : Atomic 2 := by
  refine ⟨by decide, ?_⟩
  intro g hg hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

/-- If an atomic r divides a positive EVEN gap t<2p, then r<p,
provided p>=3. The only delicate case is an odd r: both 2 and r
divide t, so their product divides t. -/
theorem atomic_divisor_even_short_gap
    (p r t : Nat) (hp : 3 ≤ p)
    (hr : Atomic r) (ht : 0 < t)
    (heven : 2 ∣ t) (hrdiv : r ∣ t)
    (hbound : t < 2*p) : r < p := by
  by_cases hr2 : r=2
  · omega
  · have hcop : Nat.Coprime 2 r :=
      atomic_distinct_coprime 2 r atomic_two hr (fun h => hr2 h.symm)
    have hprod : 2*r ∣ t :=
      hcop.mul_dvd_of_dvd_of_dvd heven hrdiv
    have hle : 2*r ≤ t := Nat.le_of_dvd ht hprod
    omega

/-- Any nonzero actually accepted offset is odd at an even anchor.
This is NOT an arbitrary prime assignment statement: the anchor
factor 2 prevents accepting any even positive offset. -/
theorem accepted_odd_of_even_anchor (n c : Nat)
    (hn2 : 2 ∣ n)
    (hc : c ∈ Anchored n)
    (hcpos : 0 < c) : c%2=1 := by
  have hcop := accepted_offset_coprime_to_anchor n c hc
    (by omega)
  have hnot2 : ¬ 2 ∣ c := by
    intro h2c
    have hgd : 2 ∣ Nat.gcd c n := Nat.dvd_gcd h2c hn2
    rw [hcop] at hgd
    have hle : 2 ≤ 1 := Nat.le_of_dvd (by decide) hgd
    omega
  have hm : c%2 ≠ 0 := by
    intro hz
    exact hnot2 (Nat.dvd_of_mod_eq_zero hz)
  have hlt : c%2<2 := Nat.mod_lt c (by decide)
  omega

/-- The first-escape PRIME BAND is forced by the exact scan:
if every atomic r<p divides n, p>=3, and p≤q<2p is atomic
and does not divide n, then q must be SELECTED.
This certifies a whole simultaneously admissible band, not just
the first missing prime. Assumption 2p≤n ensures all offsets
in the band are actual candidates. -/
theorem first_escape_atomic_band
    (n p q : Nat)
    (_hp : Atomic p) (hp3 : 3 ≤ p)
    (hq : Atomic q)
    (hpq : p ≤ q) (hqp : q < 2*p)
    (hn : 2*p ≤ n)
    (hsmall : ∀ r : Nat, Atomic r → r < p → r ∣ n)
    (hnotq : ¬ q ∣ n) :
    q ∈ Anchored n := by
  have hqpos : 0 < q := by have := hq.1; omega
  have hqn : q < n := by omega
  have h2n : 2 ∣ n :=
    hsmall 2 atomic_two (by omega)
  apply Classical.byContradiction
  intro hreject
  obtain ⟨c,hc,hcq,r,hr,hrnq,hrnc,hrgap,hunique⟩ :=
    rejected_atomic_owner n q hqpos hqn hreject
  by_cases hc0 : c=0
  · subst c
    have hrn : r ∣ n := by simpa using hrnc
    have hrq : r ∣ q := by
      have hd := Nat.dvd_sub hrn hrnq
      have hsub : n-(n-q)=q := by omega
      simpa only [hsub] using hd
    have hr_eq_q : r=q := hq.2 r hr.1 hrq
    exact hnotq (by simpa [hr_eq_q] using hrn)
  · have hcpos : 0 < c := by omega
    have hodd_c : c%2=1 :=
      accepted_odd_of_even_anchor n c h2n hc hcpos
    have hodd_q : q%2=1 := by
      have hqnot2 : ¬ 2 ∣ q := by
        intro hdiv
        have hq2 := hq.2 2 (by decide) hdiv
        omega
      have hm : q%2 ≠ 0 := by
        intro hz
        exact hqnot2 (Nat.dvd_of_mod_eq_zero hz)
      have hlt := Nat.mod_lt q (by decide : 0<2)
      omega
    have hgap2 : 2 ∣ q-c := Nat.dvd_of_mod_eq_zero (by omega)
    have hrprime : r < p :=
      atomic_divisor_even_short_gap p r (q-c) hp3 hr
        (by omega) hgap2
        (blocking_prime_divides_gap n c q r hcq hqn hrnc hrnq)
        (by omega)
    have hrn : r ∣ n := hsmall r hr hrprime
    have hrq : r ∣ q := by
      have hd := Nat.dvd_sub hrn hrnq
      have hsub : n-(n-q)=q := by omega
      simpa only [hsub] using hd
    have hr_eq_q : r=q := hq.2 r hr.1 hrq
    omega

#print axioms atomic_divisor_even_short_gap
#print axioms accepted_odd_of_even_anchor
#print axioms first_escape_atomic_band

end PrimeCausalCRT
