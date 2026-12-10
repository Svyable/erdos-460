# Novelty check: density-one divergence of the full truncated #460 sum

Checked 2026-12-06 (CST) **before** any proof work.

**Verdict: KNOWN (modulo refereeing).** It follows immediately from Eric Li, *An Average-Order
Theorem for a Shifted Pairwise-Coprime Extremal Problem*, arXiv:2606.17955 (June 2026,
unrefereed preprint), https://arxiv.org/abs/2606.17955.
- Li's (1.5) defines L(n) = Σ_{1≤d<n, P⁻(n−d)>d} 1/d. This is exactly the rough sum f(n) of
  #460 (Chojecki's reduction).
- In the proof of Theorem 1.4 (§4, the display after (4.34); the second-moment input is
  Theorem 4.8), Li shows
  L(n) = (e^{−γ}+o(1)) log log n for all but O_η(N log log log N / log log N) integers n ∈ (N, 2N].
  The proof uses a truncated second moment and a two-dimensional beta-sieve fundamental lemma
  (Lemmas 4.3–4.5).
- Rough translates are always selected, in both conventions (forum, Chojecki; Lean
  `rough_forced` in this repo). So the truncated greedy sum satisfies S_b(n) ≥ L(n), and
  S_b(n) ≥ (e^{−γ} − o(1)) log log n for almost all n.
- Li's paper does not state the #460 corollary explicitly. §12 mentions #460 only as a related
  entry. The deduction is one line, so we treat the density-one statement as known.

Other sources read:
- Forum thread https://www.erdosproblems.com/forum/thread/460 (Jan 13–15, 2026: Chojecki, Bloom,
  Barreto, Alexeev, Sothanaphan, llllvvuu, Adenwalla, Svyable). It records the forced-rough
  reduction and the average lower bound ≫ log log N. Bloom says pointwise divergence is open.
  There is no almost-all statement in the thread.
- Chojecki's note, https://www.ulam.ai/research/erdos-460-v2.pdf (v2). It proves the mean
  ≫ log log N and limsup = ∞. §6.3 says variance methods give almost-all control at each fixed
  dyadic scale. Conjecture 13 (multiscale roughness) would give pointwise divergence. The note
  does not state density-one divergence.
- S. H. Benson, "Beyond Erdős Problem #460: Forced Roughness, Dyadic Windows, and a Quantitative
  Exceptional-Set Theorem" (Jan 14, 2026, Scribd 987283760). It claims a density-one bound
  f(n) ≫ log log N **conditional on** a single-scale concentration lemma. This is the repo
  owner's own earlier note, and it should be cited as prior conditional work.
- MathOverflow 506959 ("Did I solve Erdős #460?") concerns the untruncated, trivially divergent
  version.

Still open after this check: **pointwise** divergence (Bloom's question; Chojecki's Conjecture
13). Li's Remark 4.10 says the untruncated variance bound (4.35) for L(n) is not proved; the
obstruction is the high tail T_Y(n) = Σ_{Y<d<n} I_d(n)/d.
