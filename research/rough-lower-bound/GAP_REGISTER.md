# Gap register (bridge tolls): rough lower bound for #460(iii)

Each row gives a missing or assumed step, the exact statement needed, its status, and where it is used.

| id | statement needed | status | used by |
|----|------------------|--------|---------|
| T1 | Upper-bound sieve: #{m in interval of length A : P⁻(m) > z} ≪ A/log z for 2 ≤ z ≤ A^{1/2} | CITED, quoted form Li arXiv:2606.17955v2 Lemma 4.3 (κ=1); Lean formalization in progress on the stacked #271 PR | long-band cutoff; PR2 |
| T2 | Fundamental lemma (κ=1), any residues: S = A V(z)(1+O(e^{-cs})) + O(Σ_{d≤Q}|r_d|), s = log Q/log z ≥ s₀ | CITED, same quoted form (Li Lemma 4.3) | H1 small-prime claim; G2 |
| T3 | (S1) Rosser lower weights satisfy Σ_{d∣(m,P)}λ⁻_d ≤ 1_{(m,P)=1}; (S2) Σλ⁻_d/d ≥ c₁(η)V(z) for s = log D/log z ≥ 2+η−o(1). Linear sieve: lower-bound weights λ⁻ of level D with Σλ⁻_d/d ≥ V(z)(f(s)−o(1)), f(s) > 0 for s > 2 | CITED: Iwaniec, Acta Arith. 36 (1980) 171–202 (record verified; theorem page not re-read); also Iwaniec–Kowalski Thm 11.13 as cited in Li Lemma 2.2. COMPUTED: (S1) held in every run; Σλ⁻/d ÷ V = 0.61 (η = 1/2), 0.41 (η = 1/4) | Theorem C |
| T4 | Jacobsthal bounds: Y(x) ≫ x log x log₃x/log₂x; Y(x) ≪ x² (Iwaniec) | CITED via FGKMT arXiv:1412.5029v3 eq. (1.2) and the text after (1.3) | H2 truth barrier |
| T5 | Almost-all normal order of 𝓛(n) = R(n) | CITED: Li Thm 1.4, eq. (1.11), Thm 4.8 | PR3 |
| **G-LEV** | **Hypothesis LEV(η, C₀, ρ, ψ)** (NOTES §6C): for all large n, with 𝒦(n) = {k : (log n)^{C₀} ≤ 2^k ≤ n^{1/4}}, the k with abs(ℛ_k(n)) ≤ ψ(k)·2^k/k have Σ1/k ≥ ρ·Σ_{𝒦(n)}1/k. Here ℛ_k is the remainder of the β = 2 Rosser lower weights of level 2^{k(2+η)}, sifting primes < 2^{k+1}, on I_k = (n−2^{k+1}, n−2^k] | **OPEN, CONJECTURAL**. Numerically supported for random n and the n we built by CRT (RESULTS_LEV.md); fails only at A ≲ 10·log n for CRT n (allowed by C₀ > 1). Not in Li or on the problem page (NOTES §9) | Theorem C ⇒ (iii) |
| G-EQ | Joint equidistribution of (⌊n/p⌋ mod q, {n/p}) for p ∼ A, q ≤ A^δ, i.e. {n/(pq)}; this is the H3 route, a special case of G-LEV for d = pq | OPEN | H3 |
| G-LD | Lower-deviation tail in the uniform model mod P(2A): P(Y_A ≤ η·E Y_A) ≤ exp(−c(η)A/log A) | CONJECTURAL, untested | would turn H1 counting into an almost-all statement at large A; never pointwise |
| G-PW | Pointwise transfer: from model or almost-all statements to every n | OPEN and the actual problem. No counting argument gives it (G4) | (iii) |
| G-SHAPE | Exclude G3 (almost-Jacobsthal intervals I_k at log-almost-all scales for one n) | OPEN. Equivalent in strength to G-LEV for this purpose | gravity-well contradiction |
| G-CONJ | Conjecture R(n) ≥ e^{−γ}(log log n − log log log n) − O(1) for all n | CONJECTURAL; supported by P4–P6 | sharpened H1 |
| G-MV | Variance of reduced residues mod q in short intervals (Montgomery–Vaughan 1986 / Hausman–Shapiro 1973), for an independent almost-all proof | NOT VERIFIED; not used | optional alternative to T5 |

Hypotheses at each step:
* Theorem C assumes G-LEV and uses T3. Unconditional otherwise.
* PR2 assumes T1/T2 (upper form).
* G1–G4 (gravity well) assume R(n_j) ≤ K and use T2. G4 is a counting remark, not a theorem
  about accidental n.

Theorem C (NOTES §6C), CONDITIONAL: (S1) + (S2) + LEV(η, C₀, ρ, ψ) ⇒ R(n) ≥ cρ(log log n − log log log n) − O(1).
Tolls paid: S1 and S2 are cited, LEV is assumed. Unpaid toll: LEV.
