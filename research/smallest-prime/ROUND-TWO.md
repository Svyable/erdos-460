# Erdős 460(iii), round two: inputs that are not sieves

**Status: internal research note, not a submission.** `erdos_460.parts.iii` stays open.
Written Dec 19, 2026, after PR #299. Nothing here is machine-checked except where a
Lean file is named.

## 1. What closing means

`erdos_460.parts.iii : Tendsto (roughSum true) atTop atTop`, posed as a question.
Closing it means one of two things:

- prove `R(n) → ∞` for **every** `n`, or
- give a sequence of `n` along which `R(n)` stays bounded (this is `¬ Tendsto`).

By `roughSum_tendsto_iff` (tail/RoughTail460.lean) the part above `n^ε` is bounded by
`tailConst ε`, and by `bandMassUnbounded_iff_tendsto_lowBandSum`
(tail/RoughLevBridge.lean) the dyadic-band route is equivalent to (iii). So the formal
wall is already isolated in Lean; this round did not add another conditional bridge,
because `LevDeficit`, `GoodScaleMassUnbounded` and `BandMassUnbounded` already state
it.

## 2. Directions tried and where each stops

1. **Bounded construction past log n (disproof).** An endpoint controls `n mod p`
   freely only for `p ≲ log n` (CRT size count). PR #299 measured the strongest
   adversary up to `n ≈ 10^122.6`: bands empty only up to about `Y0 ≈ log n`, and from
   band `2^10` on every endpoint gives `j · band ≈ 0.55`. Heuristic: a fixed band
   `[A, 2A)` is blocked for a proportion of residue vectors that decays roughly like
   `exp(-c A / log A)`, so no `n ≤ N` should block a band with
   `A ≥ C log N log log N`. Structured families (primorials, `kP`, `kP+1`) are already
   in research/worst-case-rough/REPORT.md and also rise. **Dead.**
2. **Primes above the band, through the actual n (owner sum).** By
   `forced_weight_eq_owner_sum`, `R(n) = 1/(n-1) + Σ_{owners p} 1/(n mod p)`. Each owner
   prime `p` marks exactly one integer `p·⌊n/p⌋` of the band, so restricting owners to
   `n mod p ∈ [A, 2A)` recounts the band exactly. Summing over `p` adds no averaging.
   Equivalently: for `p < √n` the values `⌊n/p⌋` are distinct, so sieving them by
   primes `< p` has level at most the number of primes `p ~ P`, which is below `P`.
   That is the same `s ≤ 1`. **Dead.**
3. **Every-position Jacobsthal bounds.** Iwaniec (1978): every interval of length
   `≫ z² log² z` holds an integer free of primes `≤ z`. A 2026 Hub preprint
   ("A quadratic bound for Jacobsthal's function", hub.valency.io/works/W_4xn9k9jd)
   claims `h(k) ≪ k² / (log log k)²`, still quadratic. Band `[A, 2A)` needs roughness
   `A` in an interval of length `A`, and a count `≫ A / log A`, not one element. Any
   quadratic bound reaches roughness about `√A`. **Short by a square root.**
4. **Only enough bands.** The upper sieve caps band `[A, 2A)` at `35 / log A`
   (`band_card_le`), so the bands with `n^{θ1} ≤ A ≤ n^{θ2}` add at most
   `O(log(θ2/θ1))`, a bounded amount for any fixed exponents. Bands below `log n` can
   be emptied. So `R(n) ≥ M` needs rough mass at scales `A ≤ n^{e^{-M/C}}`. Divergence
   has to come from scales between `(log n)^C` and `n^{o(1)}`, on a set of scales whose
   harmonic mass `Σ 1/j` is unbounded (`GoodScaleMassUnbounded`). No subset of fixed
   exponents is enough. **Dead as a shortcut.**
5. **Every-interval prime and almost-prime results.** Baker–Harman–Pintz gives primes
   in every `[x - x^{0.525}, x]`. Primes `n - a` with `a ≥ n^{0.525}` are rough, but
   they add only a bounded amount (heuristically about `0.475`, from
   `Σ 1/(a log n)`). Below `x^{1/2}` there is no every-interval Type II information,
   and the bands that matter are at `n^{o(1)}`. **Dead.**
6. **Literature check (Dec 19).** Li, arXiv:2606.17955, proves the band bound for
   almost all `n`. Gafni–Tao, and Ugurdogan arXiv:2610.10582, study integers whose least
   prime factor is at least the gap length inside prime gaps, the same "roughness equals
   length" shape. Their results count exceptions and do not give every-position lower
   bounds. Nothing found removes the averaging over `n`.

## 3. The exact missing theorem

For some `C, c > 0`: for every large `n`, on a set of dyadic scales
`j ∈ [C log log n, (log n)/C]` with unbounded harmonic mass,

    #{ a ∈ [2^j, 2^{j+1}) : no prime p ≤ a divides n − a } ≥ c · 2^j / j.

In Lean this is `GoodScaleMassUnbounded c` (tail/RoughLevBridge.lean), which already
implies `erdos_460.parts.iii`. It asks for integers with no prime factor below `A` in
an interval of length `A` at height `n`, with `(log n)^C ≤ A ≤ n^{o(1)}`, for every `n`.
Known tools give roughness about `√A` there (sieve with `s > 2`, Jacobsthal-type
bounds), or work only for almost all `n` (Li), or only for `A ≥ n^{0.525}` (primes).
Closing (iii) needs a new every-position input in this range. It is at least as strong
as a bounded-height Jacobsthal statement at roughness equal to length.
