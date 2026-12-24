# Erdős 460(iii): the opposite jaw below n^0.52

Scope: offsets `a < n^(13/25)` only. The range at or above `n^0.52` (remote prime
averaging, exact split) is the prime-floor lane and is not touched here; it enters
only through the merged uniform tail bound (Brun–Titchmarsh via PrimeNumberTheoremAnd).

## Exact statements (`jaw/OppositeJaw.lean`)

- `ShortDrought s`: a strictly increasing endpoint sequence, eventually divisible by
  `m!` for every fixed `m`, with `shortMass ≤ s` throughout. `GrowingDrought`: this
  for every `s > 1`.
- `UniformShortMass δ`: eventually `1 + δ ≤ shortMass n`.

## Consumers (proved)

- `not_iii_of_drought`: any `ShortDrought s` refutes FC (iii).
- `roughSum_ge_of_uniform`: the mass jaw gives the same eventual floor for the full
  FC rough sum.
- `jaws_exclusive`: the two jaws exclude each other below their gap.

Outside this package: a growing drought makes the near-floor short-mass condition
of the prime-floor lane (`near_floor_short_mass_zero`) attainable; a uniform mass
`δ` adds `δ` to any long-range prime floor (`floor_add_short_supply`).

## Falsifier (proved)

`wheelDroughtCount_density_zero`, `wheel_drought_relative_zero`: for every fixed
wheel `n ≡ r (mod Q)`, every level `s` and every `c > 0`, eventually at most a `c`
fraction of the wheel below `N` has short mass `≤ s`. So the route "a positive
fraction of drought endpoints in arbitrarily late fixed wheels" is closed: a drought,
if one exists, is a density-zero set inside every fixed wheel. Inputs: the merged
density-one theorem and the merged tail bound.

## Wall (proved pieces)

- `growing_prefix_drought` (classical primorial kill): `primorial y ≤ 4^y` kills
  every offset in `[2, y]`, so divisibility controls offsets up to about `log n`.
- `divisible_rough_iff`: beyond `y`, roughness depends only on the residues of `n`
  modulo primes in `(y, a]`, which divisibility does not choose.
- `top_band_rough_iff_prime`, `top_band_exists_iff`: on `√n ≤ a`, `2a < n`, an
  offset is rough iff `n - a` is prime. So the mass jaw on the top short band is a
  prime in every interval `(n - n^0.52, n - √n]`, below the published
  Baker–Harman–Pintz exponent 0.525; a drought there is a prime gap of length
  about `n^0.52`.

## What remains open

- Mass jaw: a uniform lower bound for the selected rough mass below `n^0.52` for
  every large `n`. Top band needs primes in intervals of length `n^0.52`; the band
  below `√n` needs a lower-bound sieve at sifting level `s ≈ 1`, where the linear
  sieve gives nothing (Jurkat–Richert `f(s) = 0` for `s ≤ 2`).
- Drought jaw: a growing short-offset drought needs residues of `n` modulo every
  prime up to `n^0.52` to cooperate, far past the Erdős–Rankin / Ford–Green–
  Konyagin–Maynard–Tao range (`~ log n · log log n …`).

Prior art: Li (arXiv:2606.17955) density-one divergence; Baker–Harman–Pintz (0.525);
Lou–Yao and Guth–Maynard (used in the prime-floor lane); Erdős–Rankin and
Ford–Green–Konyagin–Maynard–Tao (large prime gaps); Jurkat–Richert / Iwaniec
(linear sieve).
