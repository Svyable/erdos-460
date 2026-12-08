import Init

/-
Mixed prime/composite fluctuations for Erdős 460: parity annihilation.

Written companion: `MixedPrimeComposite.md`. This file is the one
Lean-verified piece of that note: the deterministic heart of the mixed-term
isolation. It is pure Nat arithmetic in core Lean (no Mathlib import):
`Finite.lean` defines `Rough m y` as `m = 1 ∨ ∀ p, p.Prime → p ∣ m → y < p`.
Taking `p = 2` there, a translate `m` that is rough at a cutoff `y ≥ 2`
satisfies `m = 1 ∨ (2 ∣ m → y < 2)`. The lemmas below show that two
opposite-parity offsets cannot both satisfy even that weakened form, because
one of the two translates is even and at least 2, so the prime 2 kills it.
In offset language: for a prime offset `p` and an even composite offset `d`,
the rough indicators `I_p` and `I_d` cannot both be 1 — identically, for
finite inputs as well as in the profinite model. Hence the even half of the
mixed covariance `M_D` is exactly `-m_D^P * m_D^{C,even}`.
-/

/-- If two offsets have opposite parity, the corresponding translates have
opposite parity, so one of them is even and at least 2. -/
theorem mixed_parity_even_witness {n u v : Nat} (hu : u < n) (hv : v < n)
    (hpar : (n - u) % 2 ≠ (n - v) % 2) :
    (2 ∣ n - u ∧ 2 ≤ n - u) ∨ (2 ∣ n - v ∧ 2 ≤ n - v) := by
  omega

/-- Two opposite-parity offsets cannot both be rough at cutoffs `≥ 2`, in
the form that only uses the prime 2 (which is all the parity argument
needs). The full `Rough` predicate of `Finite.lean` implies the hypothesis
here by taking `p = 2`. -/
theorem mixed_parity_not_both_rough {n u v : Nat} (hu : u < n) (hv : v < n)
    (hu2 : 2 ≤ u) (hv2 : 2 ≤ v) (hpar : (n - u) % 2 ≠ (n - v) % 2) :
    ¬ ((n - u = 1 ∨ (2 ∣ n - u → u < 2)) ∧
       (n - v = 1 ∨ (2 ∣ n - v → v < 2))) := by
  rcases mixed_parity_even_witness hu hv hpar with ⟨h2, hge⟩ | ⟨h2, hge⟩
  · rintro ⟨h, -⟩
    rcases h with h1 | h1
    · omega
    · exact absurd (h1 h2) (by omega)
  · rintro ⟨-, h⟩
    rcases h with h1 | h1
    · omega
    · exact absurd (h1 h2) (by omega)
