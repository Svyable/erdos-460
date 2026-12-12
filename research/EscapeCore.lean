/- Core-only Lean certificates for research/Escape.md (Erdős 460 first window).
   No Mathlib import: builds with the pinned Lean 4.36.0 toolchain alone.
   Scope: the two finite levers behind tests 11 and 31. The Selberg shell
   estimate, CRT prescription, and full divergence remain written/open. -/

import Init

namespace Erdos460Escape

/-- Test 31 (rough-forced core): a prime dividing two distinct marks
    `m < b` divides the difference, hence is at most `b - m`.
    Contrapositive: a mark `m` with no prime divisor `≤ n - m` cannot
    share a prime with any earlier mark `b ≤ n`, nor with the anchor `n`. -/
theorem prime_le_sub_of_dvd {p m b : Nat} (hm : m < b)
    (hpm : p ∣ m) (hpb : p ∣ b) : p ≤ b - m := by
  have hsub : p ∣ b - m := Nat.dvd_sub hpb hpm
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hm) hsub

/-- Test 11 (small-prime charging injection): on a pairwise coprime list
    of marks, any choice of a prime divisor per mark is injective.
    Hence marks carrying a prime factor `≤ z` inject into primes `≤ z`;
    in a shell `(A, 2A]` there are at most `z` of them. -/
theorem prime_choice_injective {l : List Nat} {f : Nat → Nat}
    (hcop : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Nat.Coprime x y)
    (hprime : ∀ x ∈ l, 2 ≤ f x)
    (hdvd : ∀ x ∈ l, f x ∣ x) :
    ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  intro x hx y hy hxy
  by_cases hne : x = y
  · exact hne
  exfalso
  have h1 : Nat.Coprime x y := hcop x hx y hy hne
  have hdvd_y : f x ∣ y := hxy ▸ hdvd y hy
  have hgcd : f x ∣ Nat.gcd x y := Nat.dvd_gcd (hdvd x hx) hdvd_y
  rw [h1] at hgcd
  have := Nat.le_of_dvd (by decide) hgcd
  have h2 := hprime x hx
  omega

/-- Corollary form used by the shell count: the charged primes are
    distinct, so their number equals the number of charged marks. -/
theorem charged_primes_nodup {l : List Nat} {f : Nat → Nat}
    (hcop : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Nat.Coprime x y)
    (hprime : ∀ x ∈ l, 2 ≤ f x)
    (hdvd : ∀ x ∈ l, f x ∣ x)
    (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨y, hy, hfy⟩ := hmem
      have hay : a = y := prime_choice_injective hcop hprime hdvd a (by simp) y (by simp [hy]) hfy.symm
      exact hnd.1 (hay ▸ hy)
    · exact ih (fun x hx y hy => hcop x (by simp [hx]) y (by simp [hy])) (fun x hx => hprime x (by simp [hx]))
        (fun x hx => hdvd x (by simp [hx])) hnd.2

end Erdos460Escape

#print axioms Erdos460Escape.prime_le_sub_of_dvd
#print axioms Erdos460Escape.prime_choice_injective
#print axioms Erdos460Escape.charged_primes_nodup
