import Init

/-
Split concentration for Erdős 460: the two Lean-verified pieces of
`SplitConcentration.md`.

1. `parity_kill` / `parity_kill_ge` — the arithmetic core of the refutation
   (§1 of the note): if `n` is odd and `p` is odd, the translate `n - p`
   is even. Hence, in the profinite model, whenever `X` is odd every odd
   prime offset `p` has `I_p = 0` (the translate is even, so the prime 2
   kills it), i.e. the prime block sum `P` is 0 on half the space. That is
   what makes the target `E|P·C − E[P]E[C]| ≤ η_D E[P]E[C]` with
   `η_D → 0` false, with `η_D ≥ 1/2`.

2. `mean_zero_identity` — the arithmetic core of the conditional-covariance
   computation (§2 of the note): for one odd prime `q`, averaging the
   pair-ratio factor `r_q` over the difference `t` uniform mod `q` gives
   exactly 1. In cross-multiplied form, with `r⁺ = q/(q-1)` (dividing
   case, weight `1/q`) and `r⁻ = q(q-2)/(q-1)²` (non-dividing case,
   weight `(q-1)/q`):
       (1/q)·r⁺ + ((q-1)/q)·r⁻ = 1/(q-1) + (q-2)/(q-1) = 1,
   and the last equality is the identity below: `(q-1)` is
   `1 + (q-2)` split across the two cases.

Pure Nat arithmetic in core Lean (no Mathlib import): Mathlib is not built
in this environment, and neither lemma needs it.
-/

/-- If `n` and `p` are both odd, the translate `n - p` is even. -/
theorem parity_kill {n p : Nat} (hp : p < n) (hn : n % 2 = 1) (hpp : p % 2 = 1) :
    2 ∣ (n - p) := by
  omega

/-- If `n` and `p` are both odd with `p + 1 < n`, the translate `n - p` is
even and at least 2 — so the prime 2 kills roughness at any cutoff ≥ 2. -/
theorem parity_kill_ge {n p : Nat} (hp : p + 1 < n) (hn : n % 2 = 1)
    (hpp : p % 2 = 1) : 2 ∣ (n - p) ∧ 2 ≤ n - p := by
  omega

/-- Mean-zero identity for one prime factor: `(q - 1) = 1 + (q - 2)`,
written multiplicatively as `(q-1) + (q-2)*(q-1) = (q-1)*(q-1)`.
This is `E[r_q] = 1` in cross-multiplied form (see the module docstring). -/
theorem mean_zero_identity {q : Nat} (hq : 2 ≤ q) :
    (q - 1) + (q - 2) * (q - 1) = (q - 1) * (q - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  show (m + 1) + m * (m + 1) = (m + 1) * (m + 1)
  calc (m + 1) + m * (m + 1)
      = m * (m + 1) + (m + 1) := Nat.add_comm _ _
    _ = (m + 1) * m + (m + 1) := by rw [Nat.mul_comm m (m + 1)]
    _ = (m + 1) * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]

#print axioms parity_kill
#print axioms parity_kill_ge
#print axioms mean_zero_identity
