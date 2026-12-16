# Erdős 460 mixed covariance: row-sign reduction to the core (REDUCTION)

Status: internal research. This does NOT solve Erdős 460, does NOT prove
`R(n) → ∞`, and does NOT yet prove the row-sign conjecture RS or the sign
of `M_D`. It proves (written, exact) that RS for all `D ≥ p` follows from
the core case `D ≤ p`, verifies RS numerically by the exact pair formula
for all odd primes `p ≤ D ≤ 30000`, and records exactly which termwise
strengthenings are false. The Lean file `MixedSignReduction.lean`
certifies `H(t) ≥ 1/2`, the pair-sign facts, and
`RS + finite bound ⟹ M_D < 0` (compile status in the PR description).

## Setup

Profinite model: `I_d = 1_{X-d avoids primes ≤ d}`, `a_d = E I_d =
∏_{q≤d}(1-1/q)`, `w_d = a_d/d`, `H(t) = ∏_{2<q≤t}(1-1/(q-1)^2)`.
For odd prime `p`, `row_p(D) = ∑_{d≤D, d composite} Cov(I_p,I_d)/d`.
Exact pair formula: opposite parity `Cov = -a_p a_d`; same parity,
`d ≠ p`: `Cov = a_p a_d (2H(min(p,d))·corr - 1)` with
`corr = ∏_{2<q≤min, q|p-d} (q-1)/(q-2) ≥ 1`.
RS: `row_p(D) ≤ 0` for all odd primes `p` and all `D`.
Strong form observed: `row_p(D)/a_p ≤ -1/12` for `D ≥ 4`.

## Theorem (reduction to the core, written proof)

If `∑_{d≤D, d composite} Cov(I_p,I_d)/d ≤ 0` for every `D ≤ p`, then
RS holds for every `D ≥ p`. In fact
`row_p(D) ≤ row_p(p)` for all `D ≥ p` up to the core term: precisely,
`row_p(D)/a_p = core_p + (d>p all-d part) - (d>p prime part)` where
`core_p = row_p(p)/a_p`, the prime part is `≥ 0` termwise, and the
all-d part is `≤ 0`.

Proof. Split composites at `p`. For `d > p`, composites = all `d`
minus primes `ℓ > p`. Prime terms: `ℓ` odd, ratio
`2H(p)·corr ≥ 1` since `H(p) ≥ 1/2` (Lean `twinH_ge_half`) and
`corr ≥ 1`; so each prime term `(ratio-1)w_ℓ ≥ 0`.
All-d part: write `ratio_d - 1 = ε_d + 1_{d odd}(2H(p)corr_d - 2)`,
`ε_d = +1` odd, `-1` even.
Parity sum `∑_{p<d≤D} ε_d w_d ≤ 0`: pair `(p+1,p+2), (p+3,p+4), …`,
`w_d` strictly decreasing, possible last unpaired term is even.
Expansion: `corr_d = ∏_{q≤p, q>2, q|d-p}(1 + 1/(q-2))
= ∑_{s|d-p} c_s`, `s` odd squarefree with primes `≤ p`,
`c_s = ∏_{q|s} 1/(q-2)`, and `∑_s c_s/s = ∏_{q≤p,q>2}(1+1/(q(q-2)))
= 1/H(p)`. Hence `2H(p)corr_d - 2 = 2H(p)∑_s c_s(1_{s|d-p} - 1/s)`.
Swap sums: coefficient of `c_s` is the bracket
`B_s = ∑_{odd d, p<d≤D, d≡p (mod s)} w_d - (1/s)∑_{odd d, p<d≤D} w_d`
(`s=1`: `B=0`). Block lemma: `B_s ≤ 0`. Indeed odd `d ≡ p (mod s)`
iff `d ≡ p (mod 2s)`; partition `(p,D]` into blocks
`(p+2(k-1)s, p+2ks]` plus a partial block. In each full block there is
exactly one odd number per odd residue mod `2s`, and the class-`p`
element is the endpoint `p+2ks`, the largest, hence smallest `w`.
In the partial block the class-`p` element `p+2(K+1)s > D` is absent.
So per block the class sum is `≤` every other odd class sum, hence
`≤` their average; summing gives `B_s ≤ 0`. ∎

Note where the old adversary went: expansion terms with `p | s` are
exactly the `d ≡ 0 (mod p)` composites. In the `d > p` all-d part they
are harmless because the block lemma needs no prime depletion — the
class element is last in its block. The `p|s` obstruction survives
only inside the core `d < p`, where in fact `s`'s primes are `≤ d < p`,
so `p ∤ s` automatically; the core obstruction is prime depletion of
the other residue classes, not `p|s`.

## Core decomposition and quantitative route

For `D = p`: `core_p = parity_C + E_C` where
`parity_C = ∑_{composite d<p} ε_d w_d ≤ -1/12` for `p > 3`
(pair odd composite `2k+1` with preceding even `2k`; `-w_4 = -1/12`
is unpaired since `5` is prime) and
`E_C = ∑_{odd composite d<p} w_d(2H(d)corr_d - 2)`.
Numerically `E_C ≤ -0.0129` for `11 ≤ p ≤ 30000` (max at `p=19`), so
`E_C ≤ 0` would give the strong form `core_p ≤ -1/12`. But `E_C ≤ 0`
is not termwise in the expansion: brackets
`B_s^C = ∑_{odd comp d<p, d≥P⁺(s), d≡p(s)} u_d - (1/s)∑ u_d`,
`u_d = 2H(d)w_d`, satisfy `max B_s^C = +0.0311` at `(p,s)=(79,35)`
(`p<1000`), `max c_s B_s^C = +0.0081` at `(19,5)`, and prime-coordinate
brackets `B_q^C` reach `+0.0258` at `(p,q)=(23,7)`. Termwise bracket
and termwise coordinate-telescoping proofs are therefore FALSE; only
the weighted sum `∑_s c_s B_s^C = E_C` is negative in range.

Alternative quantitative route via `row_C = row_A - row_P`
(`A` = all `d`, `P` = primes), for `D ≥ p`:
- `row_A(D)/a_p ≤ row_A(p)/a_p` (the `d>p` all-d part above is `≤0`),
  and `row_A(p)/a_p = parity_A + E_A^{<p} + (1-a_p)/p` with
  `E_A^{<p} = ∑_{odd d<p} w_d(2H(d)corr_d-2) ≤ -0.0156` numerically
  (`5 ≤ p ≤ 30000`, max at `p=11897`); `row_A(p)/a_p ≤ -0.1311`
  in range (max at `p=5`).
  Written bound for `E_A^{<p}`: expansion brackets `B_s^A` obey the
  block lemma from the top except one bottom partial block, giving
  `B_s^A ≤ u_m - (1/s)∑_{odd L≤d≤m} u_d` where `L = P⁺(s)` and
  `m` is the least integer `≥ L` with `m ≡ p (mod 2s)`; crucially
  `gcd(m,s)=1` (since `m ≡ p (mod s)`, `p` prime `> ` all prime
  factors of `s`), which excludes the worst case `m = L`.
  E.g. `s=3`: `B_3^A ≤ -0.0508` if `p≡1 (mod 6)`, `≤ -0.0056` if
  `p≡5 (mod 6)`. Warning: summing the per-`s` worst-case bottom
  excess over `p` gives `∑_{s<10^5} c_s (excess)_+ = 0.0569`
  (`bottom.c`, top term `s=15`: `0.0122`), too lossy against
  `parity_A ≤ -0.1988` (partial sum `d<2000`, pairs beyond negative)
  plus `g(p) ≥ -0.115`; a proof must exploit the `p`-dependence of
  `m` across `s` simultaneously, or the negative full-block excess
  discarded here. Per-`s` worst-case bottom excess alone does NOT
  close the quantitative route.
- `row_P(D)/a_p ≥ -1/4 + (1-a_p)/p + ∑_{odd prime ℓ<p} w_ℓ(2H(ℓ)-1)`
  (odd prime terms `ℓ≠p` are `≥0` termwise; use `corr ≥ 1`).
  The right side `g(p)` has `min g(p) = -0.1176` at `p=97` for
  `p ≤ 30000` and tends to `-1/4 + ∑_ℓ w_ℓ(2H(ℓ)-1) ≈ -0.09`.
So `row_A/a_p ≤ -0.12` and `g(p) ≥ -0.12` for all `p ≥ 5` would prove
RS for `D ≥ p` with margin; both are finite-computation-plus-tail
statements except a bound on `E_A^{<p}` exploiting joint
`p`-dependence (per-`s` worst case is `0.0569`, too lossy), which is
the remaining analytic lemma. Finite pieces: `parity_A(d<2000) =
-0.19881`, `∑_{ℓ≤200000} w_ℓ(2H(ℓ)-1) = 0.14752`.
The case `D < p` still needs the core with arbitrary cutoff; there
`row_C(D)/a_p ≤ -1/12` for `D ≥ 4` in range, max exactly `-1/12`
at `(p,D)=(3,4)`.

## Computation (exact pair formula, `search30000.c`)

All odd primes `p ≤ D ≤ 30000`: `max row_p(D) = 0` at `(3,3)` (no
composites, trivial); `max row_p(D)` for `D ≥ 4` is `-0.01912` at
`(28429,28429)`; `max row_p(D)/a_p = -1/12` at `(3,4)`;
`max row_A/a_p = -0.0278` at `(3,3)`, `≤ -0.1311` at `D=p`, `p≥5`.
Double-precision evaluation of the exact formula; margins
(`≥ 0.0129` normalized) dwarf a crude rounding bound (`< 10^-10`:
`≤ 30000` terms, each `≤ 1` in absolute value, products of `≤ 3245`
factors). Exact rational checks (Python `fractions`): max
`row_p(D)/a_p = -1/12` at `(3,4)` for `p < 200`, `D ≤ 500`; and
max `core_p = -1/12` at `p=5` for `5 ≤ p ≤ 2000`.

## Adversarial ledger (updated)

1. Proposer: termwise pair sign. Adversary: same-parity ratio `≥1`,
   opposite-parity `-a_p a_d`. Killed (Lean pair lemmas).
2. Proposer: expansion termwise in `s`. Adversary: `p|s` class has no
   primes to miss. Killed for `C` directly; bypassed for `d>p` by the
   all-d block lemma (class element last in block).
3. Proposer: core brackets `B_s^C ≤ 0` / coordinate effects `≤ 0`.
   Adversary: `B_35^C(79)=+0.0311`, `B_7^C(23)=+0.0258`. Killed;
   only the `c_s`-weighted sum is negative.
4. Proposer: finite `D` computation ⟹ sign of `M_D`.
   Adversary: tail bound `O((log D)^-1/2) ≫ |M_D|`. Killed; need RS
   plus uniform finite-row bounds.
5. Container check: parity conditioning dispensed with split
   concentration; the block lemma dispenses with prime-depletion
   bookkeeping for `d>p`. Remaining scaffold: core `E_C ≤ 0`
   (equivalently the bottom-excess sum bound). If `E_C > 0` for some
   large `p` but `< 1/12`, RS still holds via `parity_C ≤ -1/12`;
   the strong form `-1/12` is the first thing that would fall.

## Residual exact missing lemmas

- CORE: `∀` odd prime `p`, `∀ D ≤ p`,
  `∑_{composite d≤D} Cov(I_p,I_d)/d ≤ 0`
  (strong form `≤ -a_p/12` for `D ≥ 4`). Flip: `E_C ≤ 0`, or the
  bottom-excess bound plus finite checks; or a counterexample core
  row (none `p ≤ 30000`).
- RS + uniform finite-row tail bound ⟹ `M_D < 0` for large `D`
  (Lean `mixed_neg_of_row_sign` is the finite reduction step).
- ML-460: `T(n) → ∞` pointwise rough divergence. Unchanged; RS/`M_D`
  is the model question, not 460 itself.
