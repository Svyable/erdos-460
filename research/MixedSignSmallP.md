# Erdős 460 mixed covariance: small-`p` uniform row bounds, `M_D < 0` for large `D` (REDUCTION)

Status: internal research, **REDUCTION**. This does NOT solve Erdős 460
and does NOT prove `R(n) → ∞`. It proves, at the written-plus-computation
level of `MixedSignCoreBound.md` (#38), that the mixed covariance of the
profinite model satisfies

```
M_D ≤ -0.0046 < 0    for all D ≥ 2000001,
```

by (i) uniform-in-`D` row bounds for the headline small primes
`p ∈ {3,5,7,11,13}` — and, by the identical method, the auxiliary primes
`17 ≤ p ≤ 43`, which the adversarial ledger shows are needed to close
the crude assembly — (ii) a uniform `p = 2` row bound via the parity
tail, and (iii) the strong core bound `r_p(D) ≤ -1/12` (`p ≥ 5`) from
#38 for the tail `p > 43`, against an explicit partial sum
`∑_{43<p≤2000001} a_p/p`. The elementary lemmas and quantitative
assembly are formalized in Lean (`MixedSignSmallP.lean`, zero sorry,
standard axioms; the three numeric inputs are hypotheses there, not
Lean-certified). `M_D < 0` is a statement about the profinite model,
not about Erdős 460 itself; no `formal-conjectures` 460 statement
exists upstream, and nothing here is a Palomar submission.

## Setup and exact spec

Notation as in `MixedSignRowSign.md` / `MixedSignCoreBound.md`:
`a_d = ∏_{q≤d}(1-1/q)`, `w_d = a_d/d` (antitone: `a_d` nonincreasing),
`H(t) = ∏_{2<q≤t}(1-1/(q-1)^2) ≥ 1/2`,
`row_p(D) = ∑_{composite d≤D} Cov(I_p,I_d)/d`, `r_p(D) = row_p(D)/a_p`,
`M_D = ∑_{prime p≤D} row_p(D)/p`.
Exact pair formula: opposite parity `Cov = -a_p a_d`; same parity,
`d ≠ p`: `Cov = a_p a_d (2H(min(p,d))·corr - 1)`,
`corr = ∏_{2<q≤min, q|p-d} (q-1)/(q-2) ≥ 1`. Hence for odd `p`

```
r_p(D) = ∑_{composite d≤D} (ratio_{p,d} - 1) w_d,
ratio = 0 (d even),  2H(min(p,d))·corr (d odd).
```

For `p = 2`: `row_2(D)/2 = -parity_C(D)/4` where
`parity_C(D) = ∑_{composite d≤D} ε_d w_d`, `ε_d = +1` odd, `-1` even
(even `d`: ratio `2`, term `+w_d/2` in `row_2`; odd `d`: ratio `0`,
term `-w_d/2`).

Beginners-backwards: assume `M_D < 0` for large `D`. The `p = 2` row is
the only positive adversary (`≈ +0.092` in the limit); odd rows are
`≈ -0.39·a_p/p` each. The missing lemmas are exactly: uniform-in-`D`
upper bounds for finitely many small rows (so a finite computation at
one cutoff `D₀` controls all `D ≥ D₀`), a uniform `p = 2` bound, and a
quantitative tail. The first is the new content here: for fixed `p`
the increment `r_p(D) - r_p(D₀)` is `≤ C_p·w_{D₀+1}` — no
`log log D` loss — because the all-`d` increment cancels by parity and
by the expansion block lemma, and the prime part only helps.

## Uniform small-`p` row bound (written proof)

**Theorem.** Fix odd prime `p` and odd `D₀ ≥ p`. For all `D ≥ D₀`,

```
r_p(D) ≤ r_p(D₀) + C_p · w_{D₀+1},   C_p = 1/a_p - 2H(p) > 0.
```

Proof. Write the increment over `d ∈ (D₀, D]` as all-`d` minus prime:
composite `d` are all `d` minus primes `ℓ` (note `1 ∉ (D₀,D]`), so

```
r_p(D) - r_p(D₀) = All_p - Prime_p,
All_p   = ∑_{D₀<d≤D} (ratio_{p,d} - 1) w_d,
Prime_p = ∑_{prime ℓ, D₀<ℓ≤D} (2H(p)·corr_ℓ - 1) w_ℓ ≥ 0,
```

since `ℓ > D₀ ≥ p` gives `min(p,ℓ) = p`, `H(p) ≥ 1/2`, `corr_ℓ ≥ 1`
(Lean `uniform_row_le`). For `All_p`, `d > p` so `min(p,d) = p` and
`ratio - 1 = ε_d + 1_{d odd}(2H(p)·corr_d - 2)` with
`ε_d = +1` odd, `-1` even. The parity part is `≤ 0`: `D₀` odd, so
`(D₀,D]` pairs as `(2k, 2k+1)` with `-w_{2k} + w_{2k+1} ≤ 0`
(`w` antitone), plus a possible last unpaired even term `-w_D ≤ 0`.
For the expansion part, `corr_d = ∑_{s|d-p} c_s` over odd squarefree
`s` with prime factors `≤ p`, `c_s = ∏_{q|s} 1/(q-2)`, and
`∑_s c_s/s = ∏_{2<q≤p}(1 + 1/(q(q-2))) = 1/H(p)`, so

```
2H(p)·corr_d - 2 = 2H(p) ∑_{s>1} c_s (1_{s|d-p} - 1/s)
All_p = parity + 2H(p) ∑_{s>1} c_s B_s,
B_s = ∑_{odd d∈(D₀,D], d≡p (s)} w_d - (1/s)∑_{odd d∈(D₀,D]} w_d
```
(Lean `all_increment_le`). Each bracket `B_s ≤ w_{D₀+1}`: odd
`d ≡ p (mod s)` iff `d ≡ p (mod 2s)`; split `(D₀,D]` at the class
elements `T₀ < T₁ < … < T_k`. The first segment `(D₀,T₀]` contributes
`w_{T₀} - (1/s)∑_{odd} w_d ≤ w_{T₀} ≤ w_{D₀+1}` (drop the negative
term; `T₀ > D₀`, `w` antitone). Each full segment `(T_{i-1},T_i]`
contains exactly `s` odd numbers with the class element `T_i` largest,
hence `w_{T_i}` smallest, contributing `≤ 0` (the block lemma of
`MixedSignRowSign.md`). The final segment `(T_k,D]` has no class
element, contributing `≤ 0`. If there is no class element at all,
`B_s ≤ 0` (Lean `bracket_le_of_segments`). Finally
`∑_{s>1} c_s = ∏_{2<q≤p}(1 + 1/(q-2)) - 1 = 1/(2a_p H(p)) - 1`, since
`2a_p H(p) = ∏_{2<q≤p} (q-2)/(q-1)`; hence
`2H(p)∑_{s>1} c_s = 1/a_p - 2H(p) = C_p` (Lean `cp_eq`). ∎

Note the bound is uniform in `D` with error `O(w_{D₀})`, not
`O(a_{D₀})`: the `log log` divergence of `∑ w_d` is cancelled inside
`All_p`, and discarding `Prime_p ≥ 0` costs nothing at this scale.
This is exactly where the container is dispensed with: no
prime-depletion bookkeeping, no residue-class averaging.

## Uniform `p = 2` bound (written proof)

For `D ≥ D₀` (odd), `parity_C(D) ≥ parity_C(D₀) - a_{D₀} - 2w_{D₀+1}`.
Indeed pair `(D₀,D]` as `(2k,2k+1)`: the pair contributes
`-w_{2k} + [2k+1 composite]·w_{2k+1}
= -(w_{2k} - w_{2k+1}) - [2k+1 prime]·w_{2k+1}`;
the differences telescope to `≤ w_{D₀+1}`, a possible last unpaired
even term is `≥ -w_{D₀+1}`, and
`∑_{prime ℓ>D₀} w_ℓ = ∑ a_ℓ/ℓ ≤ a_{D₀}` by telescoping drops
`a_{ℓ-1} - a_ℓ = a_{ℓ-1}/ℓ ≥ a_ℓ/ℓ` (Lean `prime_tail_sum_le`).
Hence (Lean `row2_le_of_parity_tail`)

```
row_2(D)/2 ≤ -parity_C(D₀)/4 + a_{D₀}/4 + w_{D₀+1}/2,   D ≥ D₀.
```

The `a_{D₀}/4` loss is the crude step: it ignores the simultaneous
decrease of the odd rows. The ledger below quantifies what it costs.

## Computation (`mixed-sign-smallp.c`, long double)

`D₀ = 1000001`, exact pair formula, `r_p(D₀)` for odd `p ≤ 43`,
`parity_C(D₀) = -0.328091847801`, `a_{D₀} = 0.040638210172`,
`w_{D₀+1} ≤ a_{D₀}/(D₀+1) = 4.07e-8`. Headline uniform bounds
(`D ≥ D₀`, rounded down in magnitude; `C_p w_{D₀+1} ≤ 1.6e-7`):

| `p` | `a_p` | `H(p)` | `C_p` | `r_p(D₀)` | uniform `r_p(D) ≤` |
|---:|---:|---:|---:|---:|---:|
| 3 | 0.3333333333 | 0.7500000000 | 1.500000 | -0.220657042477 | **-0.2206** |
| 5 | 0.2666666667 | 0.7031250000 | 2.343750 | -0.366064511130 | **-0.3660** |
| 7 | 0.2285714286 | 0.6835937500 | 3.007812 | -0.378807954209 | **-0.3788** |
| 11 | 0.2077922078 | 0.6767578125 | 3.458984 | -0.392949407620 | **-0.3929** |
| 13 | 0.1918081918 | 0.6720581055 | 3.869425 | -0.388393619007 | **-0.3883** |
| 17 | 0.1805253570 | 0.6694328785 | 4.200522 | -0.399449230422 | -0.3994 |
| 19 | 0.1710240224 | 0.6673667276 | 4.512398 | -0.378207232926 | -0.3782 |
| 23 | 0.1635881954 | 0.6659878708 | 4.780935 | -0.394017824781 | -0.3940 |
| 29 | 0.1579472231 | 0.6651383964 | 5.000952 | -0.386009737664 | -0.3860 |
| 31 | 0.1528521514 | 0.6643993538 | 5.213471 | -0.389840345171 | -0.3898 |
| 37 | 0.1487210122 | 0.6638866999 | 5.396226 | -0.383546993421 | -0.3835 |
| 41 | 0.1450936704 | 0.6634717708 | 5.565156 | -0.397150294701 | -0.3971 |
| 43 | 0.1417193990 | 0.6630956530 | 5.730006 | -0.388924104202 | -0.3889 |

Tail partial sum: `∑_{43<p≤2000001} a_p/p = 0.102499208518`.
Long-double evaluation of the exact formula; `≤ 10^6` terms of size
`≤ 1`, partial sums `≤ 1` in absolute value, cumulative product
relative error `≤ 10^5 · 2^-63` — total rounding `≪ 10^-12`, dwarfed
by every margin below (`≥ 2.5e-5`). Cross-checked against an
independent double-precision implementation (agreement to `10^-12`).

## Assembly: `M_D ≤ -0.0046` for `D ≥ 2000001`

For `D ≥ 2000001 > D₀`, split `M_D = row_2(D)/2
+ ∑_{3≤p≤43} (a_p/p) r_p(D) + ∑_{43<p≤D} (a_p/p) r_p(D)`:

- `row_2(D)/2 ≤ 0.082022961950 + 0.040638210172/4 + 2.1e-8
  = 0.092182534812 ≤ 0.09219`.
- Finite rows: `∑_{3≤p≤43} (a_p/p)(r_p(D₀) + C_p w_{D₀+1})
  = -0.088265668075 ≤ -0.08826` (headline five contribute
  `-0.069563545882`; auxiliary `17..43` contribute `-0.018702122194`).
- Tail: `r_p(D) ≤ -1/12` for `p ≥ 47`, `D ≥ 4` (strong core bound,
  #38: core `≤ -1/12` for `D < p` plus the `D ≥ p` reduction), so
  (Lean `tail_contrib_le`)
  `∑_{43<p≤D} (a_p/p) r_p(D) ≤ -(1/12)∑_{43<p≤D} a_p/p
  ≤ -(1/12)(0.102499208518) = -0.008541600710 ≤ -0.00854`,
  using `D ≥ 2000001` and positivity of `a_p/p`.

Total (Lean `mixed_neg_of_small_p`):
`M_D ≤ 0.09219 - 0.08826 - 0.00854 = -0.00461 ≤ -0.0046 < 0`.
Unrounded bound: `M_D ≤ -0.004624733972`.

## Adversarial ledger

1. Proposer: five headline primes `{3,5,7,11,13}` + crude `p = 2`
   tail + `-1/12` tail close `M_D < 0`. Adversary: the same assembly
   gives `M_D ≤ +0.010080366509` — the `a_{D₀}/4 ≈ 0.01016` loss in
   the `p = 2` bound, which ignores the odd rows' simultaneous
   decrease (`Δr_p ≈ -κ_p·Δa`, `κ_3 = 1/2`, `κ_p ≈ 1.11–1.28` for
   `5 ≤ p ≤ 13`), eats the margin. Killed as stated; bypassed by
   running the identical uniform bound for auxiliary primes
   `17 ≤ p ≤ 43` (each gains `≈ (0.39 - 1/12)·a_p/p` over the tail
   bound), which closes with margin `0.0046` at an explicit threshold.
   A five-prime-only proof would need the joint increment
   `Δ(row_2/2 + ∑_{p≤13} (a_p/p) r_p) ≤ 0.0524·a_{D₀} + o(a_{D₀})`,
   whose prime-residue coefficient (mean `0.0332` over coprime
   classes mod `15015`, max `0.0653`) requires averaging
   `∑_{ℓ≡r (q)} a_ℓ/ℓ` over prime residue classes — not needed here.
2. Proposer: bound `|r_p(D) - r_p(D₀)|` termwise. Adversary:
   `∑_{d>D₀} w_d ≍ log log D` diverges. Killed; the parity +
   expansion cancellation inside `All_p` is load-bearing, and dropping
   `Prime_p ≥ 0` is free only because of it.
3. Proposer: bracket bound `B_s ≤ 0` on `(D₀,D]` directly.
   Adversary: the first segment `(D₀,T₀]` can contribute
   `≈ +w_{T₀}` (class element first, average not yet paid). Killed;
   `B_s ≤ w_{D₀+1}` is the correct uniform form, and `w_{D₀+1}`
   is small enough (`4.1e-8`) that nothing is lost.
4. Proposer: extend the finite set indefinitely / take `D₀` larger to
   shrink `a_{D₀}/4`. Adversary: `a_{D₀} ≍ e^{-γ}/log D₀`, so
   halving the loss needs `D₀ → D₀^2`-scale computation; and
   `C_p = 1/a_p - 2H(p)` grows like `log p`, harmless against
   `w_{D₀+1}` but the finite computation is `O(π(Pmax)·D₀)`.
   `Pmax = 43`, `D₀ = 10^6+1` is the sweet spot; margin `0.0046`
   needs no more.
5. Container check: the expansion scaffold now outputs a uniform
   bound with error `C_p w_{D₀+1}`, i.e. it dispenses with itself —
   finite computation at `D₀` plus the `-1/12` tail is the whole
   proof. Remaining scaffold: the #38 numeric inputs inside
   `r_p ≤ -1/12`, and the floating-point finite computation.

## Residual exact missing lemmas

- **Lean certification of the numeric inputs**: `r_p(D₀)`,
  `parity_C(D₀)`, `a_{D₀}`, and `∑_{43<p≤2000001} a_p/p` are
  long-double computations with margin `2.5e-5` against the rounded
  threshold; an interval-arithmetic or reflected-integer checker
  would be needed for a full Lean `M_D < 0` theorem. Until then this
  is a written-plus-computation result, labeled REDUCTION in Lean,
  inheriting the same status from #38's `E_C ≤ 0.148` input.
- **`E_C ≤ 0`** and the exact limit `M_∞` (numerically
  `M_D ≈ -0.06`): still open, no longer the flip for the sign.
- **ML-460** `T(n) → ∞`: unchanged; `M_D` is the model question,
  not 460 itself. Next flip for the model: quantitative rate
  `M_D → M_∞` or the joint-increment bound of ledger item 1
  (five-prime-only sign proof via prime residue averaging).
