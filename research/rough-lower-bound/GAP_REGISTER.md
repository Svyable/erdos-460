# Gap register (bridge tolls): rough lower bound for #460(iii)

Each row gives a missing or assumed step, the exact statement needed, its status, and where it is used.

| id | statement needed | status | used by |
|----|------------------|--------|---------|
| T1 | Upper-bound sieve: #{m in interval of length A : P⁻(m) > z} ≪ A/log z for 2 ≤ z ≤ A^{1/2} | CITED, quoted form Li arXiv:2606.17955v2 Lemma 4.3 (κ=1); Lean formalization in progress on the stacked #271 PR | long-band cutoff; PR2 |
| T2 | Fundamental lemma (κ=1), any residues: S = A V(z)(1+O(e^{-cs})) + O(Σ_{d≤Q}|r_d|), s = log Q/log z ≥ s₀ | CITED, same quoted form (Li Lemma 4.3) | H1 small-prime claim; G2 |
| T3 | Linear sieve: lower-bound weights λ⁻ of level D with Σλ⁻_d/d ≥ V(z)(f(s)−o(1)), f(s) > 0 for s > 2 | CITED: Iwaniec, Acta Arith. 36 (1980) 171–202 (record verified; theorem page not re-read) | Theorem C |
| T4 | Jacobsthal bounds: Y(x) ≫ x log x log₃x/log₂x; Y(x) ≪ x² (Iwaniec) | CITED via FGKMT arXiv:1412.5029v3 eq. (1.2) and the text after (1.3) | H2 truth barrier |
| T5 | Almost-all normal order of 𝓛(n) = R(n) | CITED: Li Thm 1.4, eq. (1.11), Thm 4.8 | PR3 |
| **G-LEV** | **Lemma LEV**: for a positive log-proportion of A ∈ [(log n)^{C₀}, n^{o(1)}], Σ_{A<d≤A^{2+η}} λ⁻_d r_d(I) = o(A/log A), where I = (n−2A, n−A] and r_d = 1[∃m∈I : d\|m] − A/d | **OPEN**; no verified literature reaches A = n^{o(1)} | Theorem C ⇒ (iii) |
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
