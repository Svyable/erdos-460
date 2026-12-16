# Erdős 460 mixed covariance: rigorous interval certificate for the small-`p` numeric inputs (REDUCTION)

Status: internal research, **REDUCTION**. This does NOT solve Erdős 460,
does NOT prove `R(n) → ∞`, and is not a Palomar submission (no
`formal-conjectures` 460 statement exists upstream). It upgrades the
numeric inputs of `MixedSignSmallP.md` (#39, merged) from long-double
computation to a **rigorous fixed-point interval certificate**, and
formalizes the rounding rules in Lean
(`research/MixedSignIntervalCert.lean`, zero sorry, standard axioms).
`M_D < 0` remains a statement about the profinite model.

## What changed vs #39

#39's residual ledger listed: "Lean certification of the numeric
inputs `r_p(D₀)`, `parity_C(D₀)`, `a_{D₀}`, `∑_{43<p≤2000001} a_p/p`:
long-double computations with margin `2.5e-5` against the rounded
threshold; an interval-arithmetic or reflected-integer checker would
be needed."

`research/mixed-sign-interval-cert.c` is that interval checker:

- Scale `S = 2^60`; every quantity is an integer interval `[lo, hi]`
  (`__int128`) with the exact value in `[lo/S, hi/S]`.
- Every operation rounds **outward**: addition/subtraction/negation are
  exact; multiplication by an exact rational `num/den` uses floor
  division for `lo` and ceil division for `hi`; general interval
  products take min/max of the four endpoint products and rescale by
  `S` with floor/ceil; reciprocals use `S²/hi ≤ 1/x ≤ S²/lo` rounded
  outward. No floating point anywhere in the certificate path (long
  double is used only to print intervals).
- Same recurrence, same cutoffs as #39: `D₀ = 1000001`,
  `D₁ = 2000001`, `Pmax = 43`, exact pair formula.

## Certified output (replay: CI workflow `mixed-sign-interval-cert.yml`)

Final assembly interval, rigorously containing the exact bound of the
written proof:

```
M_D bound (D>=D1)  [-0.004624733972731, -0.004624733972173]  width 5.580e-13
```

Exact integer assertions in the program (all comparisons against `S`,
no rounding): final bound `< -0.0046`; the three rounded inputs of
Lean `mixed_neg_of_small_p` (`row₂/2 ≤ 0.09219`, finite rows
`≤ -0.08826`, tail `/12 ≥ 0.00854`); headline uniform row bounds
`r₃ ≤ -0.2206`, `r₅ ≤ -0.3660`, `r₇ ≤ -0.3788`, `r₁₁ ≤ -0.3929`,
`r₁₃ ≤ -0.3883`; and the five-prime crude assembly is rigorously
positive (`[0.010080366508290, 0.010080366508790]`), i.e. the
adversarial ledger item 1 of #39 — five primes alone do not close —
is now also interval-certified, not just computed.

Interval widths: `r_p(D₀)` widths `≈ 1.2e-12`, `parity_C(D₀)` width
`8.6e-13`, tail sum width `1.4e-13`. The margin below `-0.0046` is
`2.47e-5`, seven orders of magnitude above the accumulated width.

## Lean

`MixedSignIntervalCert.lean` formalizes the certificate's rounding
rules over `ℚ`: `Mem S x I := lo ≤ S*x ∧ S*x ≤ hi`, exactness of
add/sub/neg, soundness of outward-rounded multiplication by a
nonnegative rational (`mem_mulRat`, the C `iv_mulrat`), endpoint
form, and the final assembly from the three certified inputs.
Zero sorry; `#print axioms` standard only; CI asserts both.

## Stack / bridge intersections

arXiv × MSC: **NT × PR × CA × OC** (as #39) × `68V15` (Lean rounding
soundness) × `65G40` (interval arithmetic / rigorous numerics).
Bridge: NT sieve pair formula → PR profinite covariance sign → CA
parity/expansion cancellation → OC uniform finite-row optimization →
rigorous interval replay dispensing with the floating-point scaffold.
Clone inherits the proof plan only; status does not transfer to
`R(n) → ∞`.

## Residual exact missing pieces

- The 10^6-step recurrence execution is certified in C with outward
  rounding at every step, **not** replayed inside Lean (a reflected
  Lean checker over 10^6 steps is the remaining certification gap;
  the rounding rules it would use are now Lean-proved).
- The #38 core bound numeric inputs are now interval-certified the
  same way (next section); what remains written is the expansion
  identity / block / deficit argument in `MixedSignCoreBound.md`,
  whose elementary pieces are in `MixedSignCoreBound.lean`.
- `E_C ≤ 0`, exact `M_∞`, rate `M_D → M_∞`: open.
- ML-460 `T(n) → ∞`: unchanged; `M_D` is the model question.

## Core-bound certificate (the #38 flip)

`mixed-sign-core-interval-cert.c` replays `mixed-sign-ec-bound.py`
in the same fixed-point interval arithmetic (scale `2^60`, outward
rounding, no floating point in the certificate path; 0.3s):

enumerated bottom            hi 0.055716172375369
enumerated prime             hi 0.066385445697962
tail s>200000, L<=101        hi 0.003742580977724
tail L>101 grouped           hi 0.018519050966950
E_C bound (D>100)            hi 0.144363250018006   (<= 0.148 asserted)
parity_C(99)                 hi -0.247902702345223  (<= -0.247 asserted)
small-D crude core (6..100)  hi -0.124521247922556  (<= -0.12 asserted)
assembly parity_C(99) + E_C <= -1/12  (exact integer assertion)

Two strengthenings over the float script remove its transcendental
inputs: the `L > 101` prime tail uses `a_{L-1} ≤ a_101`
(interval-computed `a_101 = 0.119126030173203`) instead of
`1/ln L` — this is why the certified `E_C` bound `0.144363` beats
the float `0.147078` — and the `s > 200000` tail's square roots use
exact integer ceil/floor sqrt bounds at scale `10^6`.  The
prime-deficit sup for `s ≤ 101` is tracked rigorously
(`total.hi/s - min_coprime class.lo`, plus the `0.0585` prime tail
from the asserted `a_2000000 ≤ 0.039`).  `D = 4, 5` give exactly
`-1/12` (`core_small_exact` in Lean), so the interval small-`D`
check covers `6 ≤ D ≤ 100`.

Overflow audit: interval endpoints reach `~126·S` (the `prod_sqrt`
tail factor), so a naive `__int128` endpoint product overflows
`2^127` and would silently underestimate the `s > 200000` tail
(UBSan catch; the pre-fix tail hi `0.003642` was below the float
`0.003741`).  `iv_mul` therefore forms the exact 256-bit product
(64-bit limbs) before rescaling by `S`, aborting if the rescaled
result leaves `__int128`; CI compiles both certificates with
`-fsanitize=undefined -fno-sanitize-recover=all`.  Corrected tail
hi `0.003742580977724`, `E_C ≤ 0.144363250018006`, still
`≤ 0.148` with the assembly margin intact.

Lean (`MixedSignIntervalCert.lean`, core section): nonnegative
interval product soundness (`mem_mul_nonneg`, the C `iv_mul` on the
core quantities), clamp soundness (`max_zero_le_of_mem`, the C
`iv_up`), and the **reflected checker** `coreCheck` — a `Bool`
check on the scaled integer upper endpoints at `S = 2^60` — with
soundness `core_le_of_check`: interval membership plus
`coreCheck = true` gives `parity + ec ≤ -1/12`, `small ≤ -0.12`,
`parity ≤ -0.247`, `ec ≤ 0.148`.  Zero sorry, standard axioms;
CI replays both C certificates and asserts the axiom list.

Exact residual after this flip: the enumeration/recurrence
execution is certified in C, not replayed inside Lean (kernel
replay of 148k prime sums is the remaining gap; rounding rules and
assembly are Lean-proved).  The expansion identity and
block/deficit lemmas remain the written proof of
`MixedSignCoreBound.md`.  `E_C ≤ 0`, exact `M_∞`, rate, and
ML-460 are unchanged/open.  Label: **REDUCTION** — not a solution
of Erdős 460, not Palomar-ready (no upstream statement).
