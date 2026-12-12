# Erdős 460 mixed covariance: core bound via parity margin (REDUCTION)

Status: internal research, **REDUCTION**. This does NOT solve Erdős 460,
does NOT prove `R(n) → ∞`, and does NOT prove the sign of `M_D` or RS
in Lean. What it does: it proves the **strong core bound**
`core_p(D) ≤ -1/12` (`p ≥ 5` odd prime, `4 ≤ D < p`) by a written
argument whose only non-elementary inputs are finite computations
(exact rational for `D ≤ 100` and `parity_C(99)`; floating-point with
margin `0.017` for the expansion bound `E_C(D) ≤ 0.147078`, `D > 100`),
formalizes the elementary lemmas and quantitative assembly in Lean
(`MixedSignCoreBound.lean`, zero sorry, standard axioms; the two
numeric inputs are hypotheses there, not Lean-certified), and extends
the falsification search to all `p ≤ 200000` plus structured residue
classes near `2·10^6`. `E_C ≤ 0` itself remains unproved — and is not
needed: the parity margin absorbs `E_C ≤ 0.148`. Combined with the
previously written reduction (`MixedSignRowSign.md`: `row_p(D)/a_p ≤
core_p` for `D ≥ p`), the strong core bound gives the strong row-sign
bound `row_p(D)/a_p ≤ -1/12` for `p ≥ 5`, `D ≥ 4`, at the same
written-plus-computation level. The sign of `M_D` still needs uniform
finite-row bounds for small `p` (see Residual); RS/`M_D` are **not**
claimed as Lean theorems.

## Setup and exact spec

Notation as in `MixedSignRowSign.md`: `a_d = ∏_{q≤d}(1-1/q)`,
`w_d = a_d/d`, `H(t) = ∏_{2<q≤t}(1-1/(q-1)^2) ≥ 1/2` (Lean
`twinH_ge_half`), `u_d = 2H(d)w_d`. For odd prime `p` and `D < p`,

```
core_p(D) = ∑_{composite d≤D} Cov(I_p,I_d)/(a_p d)
          = parity_C(D) + E_C(D),
parity_C(D) = ∑_{composite d≤D} ε_d w_d,   ε_d = +1 odd, -1 even,
E_C(D) = ∑_{odd composite d≤D} w_d (2H(d)corr_d - 2),
corr_d = ∏_{2<q≤d, q|p-d} (q-1)/(q-2).
```

**CORE (strong form):** `core_p(D) ≤ -1/12` for all odd primes
`p ≥ 5` and `4 ≤ D < p`. (Equality at `D = 4, 5`: `core = -w_4`.)
Beginners-backwards: assume CORE; the parity part is already
`≤ -0.247` for `D > 100`, so the missing lemma is not `E_C ≤ 0`
(observed max `-0.0129` at `p = 19`, unproved) but the far weaker
uniform bound `E_C(D) ≤ 0.164` for `D > 100`, plus a finite check
for `D ≤ 100`. That weaker bound is what the expansion gives.

## Falsification search (wider / structured, exact pair formula)

`mixed-sign-core-search.c` (OpenMP, `corr` by `q`-sieve; validated
against the `D ≤ 30000` results of `MixedSignRowSign.md`):

- All odd primes `p ≤ 200000`: `max E_C(p) = -0.0128842801` at
  `p = 19` (`p ≥ 11`); `max core_p(p-1) = -1/12` at `p = 5`;
  `max_{4≤D<p} core_p(D) = -1/12` at `(p,D) = (5,4)`;
  `max_{D<p} E_C(D) = +0.0047619048` at `(p,D) = (79,9)` (the single
  term `d = 9`; `E_C(D)` can be positive for small `D`, so no
  termwise or small-`D` sign claim).
- Structured: one prime near `2·10^6` in each of the 480 coprime
  residue classes mod `3·5·7·11 = 1155`
  (`mixed-sign-structured.py` + `mixed-sign-core-eval.c`):
  max `E_C = -0.037321` at `p = 2000959`, max core `-0.367356`.
  No counterexample; `E_C` is comfortably negative at large `p` in
  every small-modulus class, but this is evidence, not proof.

Double-precision evaluation of the exact formula; margins
(`≥ 0.0129`) dwarf rounding (`< 10^-10`).

## Proof of the strong core bound (written + computation)

### 1. Small `D ≤ 100`: exact rational

`corr_d ≤ corr_max(d) := ∏_{2<q≤d, q∤d} (q-1)/(q-2)`: factors are
`> 1`, and `q | d` with `q | p-d` would give `q | p`, impossible for
`q ≤ d < p` (Lean `corr_le_corr_max`). Hence
`core_p(D) ≤ parity_C(D) + ∑_{odd composite d≤D} w_d(2H(d)corr_max(d)-2)`,
a rational number depending only on `D`. Exact computation
(`mixed-sign-ec-bound.py`, `fractions`): maximum over `4 ≤ D ≤ 100`
is `-1/12`, attained at `D = 4`. (The crude per-`d` bound fails for
`D ≥ 161` — `corr_max(d) ≍ log d` — which is why large `D` needs the
expansion; adversarial ledger item 1.)

### 2. Parity margin for `D > 100`

`w_d` is decreasing (`a_d` nonincreasing). Group composites as
`d = 4` and pairs `(2k, 2k+1)`, `k ≥ 3`: pair contribution
`-w_{2k} + [2k+1 composite] w_{2k+1} ≤ 0` (Lean `pair_nonpos`), and
`parity_C(2K) = parity_C(2K-1) - w_{2K}`. Hence
`parity_C(D) ≤ parity_C(99)` for `D ≥ 99`, and exact rational
`parity_C(99) = -0.247903… ≤ -0.247`.

### 3. Expansion bound `E_C(D) ≤ 0.147078` for `D > 100`

Write `corr_d = ∑_{s|p-d} c_s` over odd squarefree `s` with prime
factors `≤ d`, `c_s = ∏_{q|s} 1/(q-2)`, and
`2w_d = u_d/H(d) = u_d ∑_s c_s/s` (since
`∑_s c_s/s = ∏_{q≤d}(1+1/(q(q-2))) = 1/H(d)`). The `s`-sum is finite
(`s` ranges over subsets of primes `≤ D`). With `L = P⁺(s)` the
largest prime factor,

```
E_C(D) = ∑_{s>1} c_s B_s^C,   B_1^C = 0,
B_s^C = ∑_{odd comp. L≤d≤D, d≡p (s)} u_d - (1/s)∑_{odd comp. L≤d≤D} u_d.
```

(Expansion identity verified numerically against the direct sum,
e.g. `(p,D) = (79,37), (101,37), (43,42)`, agreement `10^-15`.)
Split odd `d ≥ L ≥ 3` into composite + prime:
`B_s^C = B_s^{odd} - B_s^{prime}`, so

```
B_s^C ≤ bottom_+(p,s) + prime_deficit(p,s,D),
prime_deficit = (1/s)∑_{prime L≤l≤D} u_l - ∑_{prime l≤D, l≡p (s)} u_l.
```

*Bottom bound.* Class elements `d ≡ p (mod 2s)` in `[L,D]`:
partition `[L,D]` into bottom block `[L,T_0]` (`T_0` = least class
element `≥ L`), full blocks `(T_{i-1},T_i]`, top partial `(T_k,D]`.
Full blocks contribute `≤ 0` (exactly `s` odd numbers, `u` decreasing,
class element last — Lean `block_nonpos`); top partial contributes
`≤ 0` (no class element); bottom contributes
`u_{T_0} - (1/s)∑_{odd L≤d≤T_0} u_d`, maximized at the smallest
admissible `T_0` (Lean `bottom_le_bottom_of_le`), i.e. the least odd
`T ≥ L` with `gcd(T,s) = 1` (note `gcd(p,s) = 1` as prime factors of
`s` are `< p`). Call the max with `0` `bottom_+(s) ≤ u_{L+2}`
(`u` decreasing, `T > L`).

*Prime deficit.* `u_l = 2H(l)a_l/l ≤ (3/2)a_l/l` for prime `l ≥ 3`
(`H(l) ≤ 3/4`), and `∑_{prime l>N} a_l/l ≤ a_N` by telescoping drops
`a_{l-1} - a_l = a_{l-1}/l ≥ a_l/l` (Lean `prime_drop_sum_le`).
With `a_{2000000} = 0.038696… < 0.039` (direct product), the prime
tail beyond `2·10^6` is `≤ 0.0585`. For `s ≤ 101` the script computes
`sup_{r coprime to s, D>100} prime_deficit` exactly from prime sums
to `2·10^6` plus the tail bound; for `s > 101`,
`prime_deficit ≤ P_L/s`, `P_L = ∑_{prime l≥L} u_l` bounded likewise.

*Summation over `s`.* Enumerate `s ≤ 200000` with `L ≤ 101`
(4564 values; bottom exact, prime deficit as above): contribution
`0.122102` (bottom `0.055716` + prime `0.066385`; largest single term
`s = 3`: `0.039770`, then `s = 5`: `0.017743`, `s = 15`: `0.015076`).
Tail `s > 200000`, `L ≤ 101`, grouped by `L` (`s = Ls'`,
`∑_{s'>X} c_{s'} ≤ X^{-1/2}∏_{q<L}(1+√q/(q-2))`, similarly with
`c_{s'}/s'`): `0.003741`. Tail `L > 101`, grouped by `L`:
`∑_{s'} c_{s'} = ∏_{2<q<L}(q-1)/(q-2) = 1/(2a_{L-1}H(L-1))`, and
against `bottom_+ ≤ u_{L+2} ≤ (3/2)a_{L-1}/(L+2)` the `a_{L-1}`
cancels (Lean `grouped_bottom_le`), giving
`≤ 3/(2(L+2)(L-2))`; prime part
`≤ 3a_{L-1}/(L(L-2)) ≤ 3/(ln L · L(L-2))` using
`a_t ≤ 1/ln(t+1)` (Euler product `∏_{q≤t}(1-1/q)^{-1} ≥ ∑_{n≤t}1/n
≥ ln(t+1)`). Summing over integers `≥ 102` (primes are a subset,
telescoping series): `0.021235`. Total:

```
E_C(D) ≤ 0.122102 + 0.003741 + 0.021235 = 0.147078 ≤ 0.148,  D > 100.
```

### 4. Assembly

`D > 100`: `core_p(D) ≤ -0.247 + 0.148 = -0.099 ≤ -1/12`
(Lean `core_le_of_parity_add_ec`; margin `0.017`).
`4 ≤ D ≤ 100`: §1. Hence CORE strong form, and with the written
`D ≥ p` reduction, `row_p(D)/a_p ≤ -1/12` for `p ≥ 5`, `D ≥ 4`
(Lean assembly `row_le_of_core`, reduction as hypothesis).

## Adversarial ledger (updated)

1. Proposer: per-`d` `corr_max` bound for all `D`. Adversary:
   `corr_max(d) ≍ log d`, crude bound exceeds `-1/12` from `D = 161`.
   Killed for large `D`; exact only as finite check `D ≤ 100`.
2. Proposer: `E_C ≤ 0` termwise / bracketwise. Adversary: earlier
   brackets `B_35^C(79) = +0.0311`; `E_C(9) > 0` at `p = 79`.
   Killed; bypassed — parity margin absorbs `E_C ≤ 0.148`.
3. Proposer: per-`s` worst residue simultaneously. Adversary: residues
   mod different `s` are correlated through `p`; worst-case sum is
   lossy but still closes with margin `0.017`. Joint-`p` optimization
   is available slack, not needed.
4. Proposer: prime deficit sup over all `D`. Adversary: sup at small
   `D` (`s = 3`: `0.0806` at `D = 5`) breaks the bound; restricting
   to `D > 100` (small `D` handled exactly) gives `0.0398`. The
   `D`-split is load-bearing.
5. Container check: expansion scaffold remains, but its output is now
   a number with margin, not a sign conjecture. Remaining scaffold
   for `M_D`: uniform finite-row bounds (below).

## Residual exact missing lemmas

- **Numeric inputs interval-certified** (update): `parity_C(99) ≤
  -0.247`, `E_C ≤ 0.144263 ≤ 0.148`, small-`D` crude core `≤ -0.12`
  for `6 ≤ D ≤ 100` (`D = 4,5` exactly `-1/12`), and the assembly
  `parity_C(99) + E_C ≤ -1/12` are now replayed in fixed-point
  interval arithmetic by `mixed-sign-core-interval-cert.c`, with a
  reflected Lean checker (`coreCheck` / `core_le_of_check` in
  `MixedSignIntervalCert.lean`).  See `MixedSignIntervalCert.md`.
  Remaining certification gap: the enumeration execution is in C,
  not replayed inside Lean, and the expansion/block/deficit
  argument above is written (elementary pieces in Lean).  CORE/RS
  remain labeled REDUCTION.
- **`E_C ≤ 0`** (observed max `-0.0129`): still open, no longer the
  flip for CORE. Flip would need joint-`p` residue optimization or a
  new identity; search evidence to `200000` + structured classes.
- **`M_D < 0`**: RS strong form gives `row_p/p ≤ -a_p/(12p)`, whose
  sum over odd `p` is `≈ -0.02`, not enough against `row_2/2 ≈
  +0.079`. Next flip: uniform-in-`D` upper bounds for rows
  `p ∈ {3,5,7,11,13}` (limits `row_p/a_p ≈ -0.36`) via the same
  expansion applied to the `d > p` all-`d` part, or averaged rows.
  Then `mixed_neg_of_row_sign` (Lean, merged #37) closes `M_D < 0`
  for large `D`.
- **ML-460** `T(n) → ∞`: unchanged; this is the model question.
