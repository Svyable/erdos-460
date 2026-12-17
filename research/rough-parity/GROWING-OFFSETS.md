# Erdős 460(iii): growing offsets at parity-trap endpoints

Question left by the parity trap (#291): at an even endpoint `n` with every
odd prime `p ≤ y` dividing `n + 1`, rough offsets `a ≤ y` are exactly
`2^k − 1` with mass `≤ 2`. Do offsets growing with the endpoint rescue
divergence of the rough mass `R(n)`, or does the trap extend?

## THEOREM (Lean, `ParityShadow.lean`, standard axioms only)

- `odd_prime_dvd_succ_gt_of_rough`: for a rough offset `a` of any size,
  every odd prime divisor of `a + 1` exceeds `y`. So `a + 1 = 2^k·m` with
  `m` odd and all prime factors of `m` above `y`.
- `rough_lt_two_mul_succ_eq_two_pow`: the classification extends to
  `a < 2y` (a non-power `a + 1` is divisible by `2` and by an odd prime
  above `y`, hence `≥ 2(y+1)`).
- `nonpower_rough_gt_two_mul`: the first non-power rough offset is `> 2y`.
- `rough_prefix_lt_two_mul_le_two`, `forced_prefix_lt_two_mul_le_two`:
  weighted prefix below `2y` has mass `≤ 2`, in offset coordinates and in
  the repository's `Erdos460.weight`/`roughSet` coordinates.

So no rescue below `2y`; any rescue comes from `a > 2y` with
`a + 1 = 2^k·m`, `m > 1`, prime factors of `m` above `y` — first instance
in the data is `a = 2p − 1` for the next prime `p > y`.

## COMPUTATIONAL (script `growing_offsets.py`, output `growing_offsets_output.json`)

Trap endpoints `n = (product of odd primes ≤ y) − 1`, full rough mass by
doubling bands:

| y | n | R(n) | mass a<2y | mass a≥2y | first non-power a |
|---|---|---|---|---|---|
| 7 | 104 | 1.794859 | 1.476190 | 0.318668 | 21 |
| 11 | 1154 | 2.047942 | 1.542857 | 0.505085 | 25 |
| 13 | 15014 | 2.187892 | 1.542857 | 0.645035 | 33 |
| 17 | 255254 | 2.317019 | 1.542857 | 0.774162 | 37 |
| 19 | 4849844 | 2.473214 | 1.575115 | 0.898099 | 45 |

Per-band mass at `y = 19` stays in `[0.0427, 0.0462]` across bands
`2^10 … 2^21` — it does not decay across the computed range, so the mass
beyond `2y` grows with the number of bands. Controls, all asserted in the
script: exact primorial controls (mass over `a ≤ y` is `1` at `n = kP`,
`3/2` at `n = kP + 1`, `k = 1, 2`, `y = 7, 11, 13`); independent
brute-force rough test agrees at `y = 7, 11`; every computed rough offset
satisfies the Lean boundary conditions (odd, odd prime factors of `a + 1`
above `y`, power form below `2y`, first non-power above `2y`).

## EXACT WALL / labels

This is not a proof or disproof of 460(iii). Computationally, this trap
family does not stall: growing offsets appear to rescue divergence along
it, so it is not a bounded-subsequence (refutation) construction — growth
on this family rules out this construction, not the worst case. The
divergence side still needs a uniform per-band lower bound for some
endpoint family (the survivor/LevDeficit wall); the refutation side needs
an endpoint family whose per-band mass actually decays. Next flip: prove
or falsify a per-band lower bound `≥ c > 0` for bands `2^j`, `j` up to
`log2 n`, at trap endpoints — equivalently control rough offsets
`a = 2^k·m − 1` with `m` prime above `y` against prime divisors of `n − a`
in `(y, a]`.
