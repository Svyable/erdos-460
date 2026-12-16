# Erdős 460 (i)/(iii): exact Chojecki concentration, bounded-deficit wall

Exact labels: **PURE Lean reduction/wall** (`FC460Chojecki.lean`), **computational**
finite oracle (`research/check_chojecki_exact.py`), **heuristic** sieve models below.
This is **not** a proof of 460(i) or 460(iii), not Palomar, no novelty claim:
Chojecki's forced sum and Li's average/almost-all results are prior art
(arXiv:2606.17955; repo `ChojeckiAlmostAll.lean`).

## Certified core (Lean, standard axioms only)

- `roughSum_eq_chojeckiF`: pointwise, both conventions,
  rough subsum `= chojeckiF n = ∑_{0<a<n, P⁻(n-a)>a} 1/a`.
  Rough offsets are forced; the scan adds/removes nothing rough.
- `totalSum_eq_proper_add_chojeckiF`, hence (iii) ⇒ (i).
- `tendsto_roughSum_iff_chojeckiF`: (iii) ⇔ `chojeckiF → ∞` (liminf side).
- `not_tendsto_chojeckiF_iff_bounded_deficit`: (iii) falsifier is exactly
  `∃ C, ∀ K, ∃ n ≥ K, chojeckiF n ≤ C`. Finite tables never falsify.
- `not_tendsto_totalSum_iff_joint_bounded`: (i) falsifier is exactly joint
  boundedness of rough **and** proper at the *same* arbitrarily large `n`.
- `proper_rescue_of_bounded_deficit` (**the wall**): if (iii) fails with
  deficit bound `C₀` and (i) holds, proper sum exceeds every bound at
  arbitrarily large deficit points `chojeckiF n ≤ C₀`. Proper endpoints
  rescuing rough-deficit `n` is the *only* mechanism separating (i)/(iii).
- `frequently_chojeckiF_ge_of_tendsto_totalSum`: (i) ⇒ limsup `chojeckiF = ∞`,
  using certified frequently-`≤43` proper sum (negation of (ii)).
  So (i) = limsup concentration, (iii) = liminf; gap = bounded-deficit side.
- Controls: `roughSum b 1 = 0`, `roughSum b 2 = 1` (primorial 2, exactly 1);
  oracle: `f(3) = 3/2` (primorial+1, exactly 1.5), `f(6) = 6/5`.

## Plateau split (computational, exact finite values)

Above `a ≥ √n` rough `n-a > 1` must be prime (composite has
`P⁻ ≤ √(n-a) < a`); oracle asserts composite band mass `= 0` there.
Doubling bands at primorials (prime mass per band ≈ `log 2 / log n`,
the plateau; ~`log₂ n` bands ⇒ `O(1)` total, observed ≈ 0.46):

| n | f(n) | e^{-γ}loglog n | log2/log n | prime band range above √n |
|---:|---:|---:|---:|---|
| 210 | 1.556991 | 0.941318 | 0.129630 | 0.082–0.178 |
| 2310 | 1.762276 | 1.149334 | 0.089496 | 0.083–0.094 |
| 30030 | 1.809063 | 1.309947 | 0.067231 | 0.061–0.068 |
| 510510 | 1.973511 | 1.446265 | 0.052738 | 0.050–0.054 |

All growth is below `√n`; primorial discount vs generic `n` is `O(1)`,
not growing suppression, at every computed scale (evidence, not proof).

## Five attacks (log scale, probabilistic sieve; predictions + falsifiers)

1. **Mertens/Buchstab independent model** (heuristic; average PURE via Li).
   `P(a rough) ≈ e^{-γ}/log a` for `a = n^α`, `α` small, Buchstab
   `ω(1/α)/log a` in transition. Prediction: mass below `n^{1/4}` is
   `e^{-γ}(loglog n - log 4) + O(1)`, i.e. all but `O(1)` of divergence
   already below `n^{1/4}`; shell `(A,2A]` contributes `O(1/log A)`
   per doubling (epsilon tail). Falsifier: a deficit sequence with
   sub-`n^{1/4}` mass `≤ C` — needs covering of offsets `≫ log n`,
   CRT-height obstruction. Kill criterion: uniform lower sieve bound
   on `[2, n^{1/4}]` for *every* residue class of `n`.
2. **CRT periodic covariance / variance** (conditional Lean in repo;
   almost-all PURE in literature). Prediction: variance `O(1)`,
   `f(n) = e^{-γ}loglog n + O(1)` density-one; worst residue suppresses
   only `O(1)`. Falsifier: residue system mod primorial `59#` (or any
   fixed primorial) forcing deficit growing with scale — but fixed
   modulus only kills offsets `≤ 59`, recovering thereafter; baseline
   `∏_{p≤59}(1-1/p) = 0.13378` vs Mertens `e^{-γ}/log 59 = 0.13770`
   (steering figure `.716` recovery: **CLAIM, unverified here**, not used).
   Kill criterion: growing-modulus covariance with `o(1)` transfer error.
3. **Prime plateau / Hardy–Littlewood** (heuristic above `√n`;
   composite-zero PURE elementary). Prediction: each doubling band
   prime mass `~ log 2/log n`, plateau total `→` const `≈ 0.46–0.5`,
   never diverges, never rescues a deficit by more than `O(1)`.
   Falsifier: band mass `≫ log2/log n` infinitely often (prime-gap
   clustering) — would help (iii), hurt nothing; or plateau `→ 0`
   along deficit sequence (prime deserts at endpoints `n-a`).
4. **Composite/semiprime Buchstab band** `n^{1/4} < a < √n` (heuristic).
   Prediction: composite rough mass `O(1)` total, decaying per band
   (oracle: 30030 bands 0.076, 0.050, 0.010, 0.007, then 0).
   Falsifier: composite mass bounded below per band over `≫1` bands
   along a sequence — that would *prove* divergence there; conversely
   suppressing it costs nothing asymptotically, so attacks must not
   spend the deficit budget here.
5. **Proper-endpoint rescue** (PURE wall above; mechanism open).
   Distinguishes (i) from (iii) exactly: (i) without (iii) iff proper
   sum is unbounded precisely at bounded-`chojeckiF` points, despite
   proper mean `O(N)` and frequently `≤ 43`. Prediction (heuristic):
   proper mass at primorial/deficit `n` stays `O(1)`-ish, so no rescue,
   (i) ⇔ (iii) in truth. Falsifier of that prediction: explicit
   sequence `n_k` with `chojeckiF n_k ≤ C₀` and proper sum `→ ∞`;
   falsifier of (i) itself: joint bounded sequence (Lean criterion).
   Kill criterion: proper-sum upper bound `O(1)` *conditioned* on
   `chojeckiF n ≤ C₀`, or a deficit sequence with bounded proper part.

## Residual

One lemma flips everything: uniform pointwise lower bound
`chojeckiF n ≥ c loglog n` (or `→ ∞`) for all large `n` — equivalently
no bounded-deficit sequence. Everything above concentrates (i)/(iii)
onto exactly that, with the proper-rescue wall as the only detour.

## Möbius / both-directions addendum (heuristic + conditional Lean)

- **Inside (force rough survive):** rough indicator is exactly
  `∑_{d ∣ n-a, p∣d ⇒ p≤a} μ(d)` (finite Möbius inversion over small
  prime divisors). Truncating at `d ≤ D` gives lower/upper sieve weights
  by parity of `Ω(d)`; divergence needs signed cancellation uniform in
  the residue `n mod d` for `d` up to `n^ε` — short-scale Möbius inside
  the band, both signs. Falsifier: residue class where truncated Möbius
  sum stays `≤ 0` on every band below `n^ε` (adversarial suppression).
- **Outside (bounded subsequence):** same identity read backwards:
  a bounded-deficit sequence needs Möbius mass to cancel the
  `e^{-γ}loglog n` main term at *every* scale simultaneously, i.e.
  covering-system coherence across bands; CRT height makes fixed
  moduli recover (primorial controls above), so suppression must grow.
- **Band lock (PURE conditional, `bandMass_le_one` +
  `tendsto_chojeckiF_iff_below_of_tail_bound`):** elementary band mass
  `≤ 1`; sharp `O(1/log A)` per doubling band would bound the tail
  above `n^ε` by `O_ε(1)`, locking (iii) iff truncated sum below
  `n^ε` diverges. Missing input named exactly; not proved here.
