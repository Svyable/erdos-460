# Red-team pass on ALMOST-ALL.md (separate adversarial reading)

Verdict: **SURVIVES**, with the scope limits stated below. Each attack was checked against the text.

1. *Is the two-point density right at p = 2?* If h is odd, then n−a and n−d2 have opposite
   parity, so one of them is even. Since a ≥ 2 means 2 ≤ a, the product I_a·I_d2 is 0. This
   matches c_2 = 0. For a = 1 the product over p ≤ 1 is empty, C_1 ≡ 1 and Cov = 0. Correct,
   because I_1 ≡ 1. ✓
2. *Can κ be negative and break Σ|κ| = Σκ?* α_p = 1 − 1/(p−1)² ∈ [3/4, 1) for p ≥ 3, α_2 = 0,
   and β_p > 0. So κ ≥ 0. ✓
3. *Is Abel valid when F has a jump to 0 at h = D − a?* Lean `abel_bound` only assumes
   F(h+1) ≤ F(h) and F ≥ 0. The indicator cutoff preserves both. ✓
4. *Exchange of Σ_q and Σ_h?* Both sums are finite (q | P(a), h ≤ D − a). ✓
5. *Does density of {R_D ≤ T} equal the Haar probability?* R_D(n) is periodic mod P(D) once
   n > D. The natural density of a periodic set is the proportion of residues in one period,
   and that proportion is the Haar measure of the cylinder set. ✓
6. *Is S_b ≥ R_D valid in both conventions?* A rough d is compatible with every earlier selected
   offset e < d (a common prime would divide d−e < d, contradicting roughness). In the
   zero-included convention it is also coprime to n: gcd(n−d, n) = gcd(n−d, d) = 1. Formalised
   as `rough_forced`. ✓
7. *Overreach check.* The note does not claim pointwise divergence, an exceptional-set rate, a
   full variance bound for L(n), or novelty. ✓
8. *Hidden circularity with Li?* None. Theorem A uses no result from Li. Theorem B uses only
   Mertens. ✓
9. *Possible weakness.* B1 (Mertens) is imported. A fully Mathlib-only proof would need
   V(d) ≫ 1/log d. Mathlib's Chebyshev/Mertens coverage was not checked in this pass.
