# Erdős #460 — excess lemma: false through delayed acquisition; decomposition + audit

Research only; no resolution, priority claim, Palomar submission or merge.
Base: PR #43 head `82acd0e2fa29b1be0364152957af6201ddd0c2ab`
(`research/Middle.md`, `research/DelayObstruction.md`), Lean 4.36.0.
Existing branches untouched; this note stacks on PR #43.

Labels: PURE = Lean exit 0, standard axioms, zero sorry.
WRITTEN = human proof / cited classical input, not Lean-checked.
COMPUTATIONAL = exact finite replay. OPEN = not proved.

## Target, restated exactly

`n = P(Y)` primorial, anchored greedy offsets `1 <= a < n`,
`D = floor(sqrt(n-1))`, `M(Y) = sum_{a selected, Y<a<=D} 1/a`.
For a witness assignment (one blocking prime per rejected offset),
`H_a` = sum of `1/p` over distinct qualifying assigned primes at
middle owner `a`, qualifying meaning some assigned use
`p/Y^2 <= a < d <= p^((log2 log2 p)^4)`.
PR #43 written prefix-cover bound: `sum_a H_a >= c log Y`.
Proposed sufficient excess lemma: some assignment with
`sum_a max(H_a - sqrt(log Y)/a, 0) = o(log Y)`, which would force
`M(Y) >> sqrt(log Y)` by transfer. **This is false** (written
theorem, `DelayObstruction.md` at the base head, audited below):
there are absolute `b,c>0` such that for large `Y`, every
assignment and every `0 <= T <= b log Y`,
`c log Y <= E(T) << log Y`. Delayed acquisition alone forces the
excess; multiple ownership is not needed. This settles neither
boundedness of `M(Y)` nor Erdős 460: large excess is compatible
with either behaviour of `M`. The capped-charge route to
`M(Y) >> sqrt(log Y)` is dead; a direct lower bound on selected
offsets, or a bounded subsequence, needs information beyond it.

## PURE finite core (`MiddleExcessCore.lean`)

With `T = K^2` (target `K = (log Y)^{1/4}`), light primes are those
with delay `a <= K*p`, heavy-delay primes have `a > K*p`.

1. **Transfer.** `totalMass <= K^2 * totalWeight + totalExcess`.
2. **Dichotomy.** Total excess `<=` heavy-delay mass `+` light mass
   of high-multiplicity owners (`> K` light primes). An owner with
   at most `K` light primes has zero light excess at allowance
   `K^2/a` (per-prime `1/p <= K/a`, summed).
3. **Product budget.** `a^m <= K^m * prod p_i` for `m` light primes;
   if `prod p_i <= n` then `a^m <= K^m * n`, i.e.
   `m * log(a/K) <= log n ~ Y`.
4. **Controls.** Constant-1 transfer fails at one owner
   (`a=29, p=19`, excess exactly `10/551`); two light primes at
   `K=2` have zero excess; four light primes at `K=2, a=29` have
   positive excess with zero heavy mass (multiplicity alone);
   delay exactly `K` is light with per-prime equality.
5. **Local no-go.** Replicating the multiplicity owner makes total
   excess grow linearly with zero heavy mass. Per-owner data
   (delay, multiplicity, product budget) cannot bound excess;
   distinctness and exact-primorial causality are essential.
   (Replication reuses primes, which the actual assignment
   forbids — precisely the point.)
6. **Missed-window charge.** If a fibre contains a prime with
   delay `a > 2T*p`, its whole charge is at most twice its excess
   at allowance `T/a`; summing,
   `totalMass <= earlyMass + 2 * totalExcessT`, where early owners
   have all delays `<= 2T`. This is the finite summation step of
   the delay obstruction; the analytic early-mass bound is
   written only.

Lean 4.36.0 core-only, `-DwarningAsError=true` exit 0, zero sorry,
`#print axioms` for the eleven headline declarations all subsets of
`[propext, Classical.choice, Quot.sound]`.
Checker `check_middle_excess.py` PASS under `python3` and
`python3 -O`: exact controls above plus 3000 random
decomposition/transfer/product-budget trials.

## Audit of the written disproof (WRITTEN, not Lean, not refereed)

`DelayObstruction.md` argument, checked step by step in this pass;
no fatal gap found, load-bearing inputs are cited classical
theorems (prefix-cover lemma and Escape interval sieve from
PR #43, Erdős–Turán discrepancy, Suzuki exponential-sum estimate
arXiv:1811.02556 Lemma 7, Selberg upper sieve, Mertens/Chebyshev):

1. **Localization.** Prefix-cover restarted at `L0 = ceil(Y^{3/4})`
   gives distinct middle-owner witness mass `>= c0 log Y` in
   `I = (2^{L0}, D]`, since `log(L*/L0) >= (1/4)log Y - O(log log Y)`.
   Owner-1 mass in `I` is negligible; qualifying size restrictions
   survive (use bound by block construction, `p > aY^2` discard
   costs `o(1)`).
2. **Cofactor window.** Owner `a <= Jp` forces
   `floor(n/p) - floor(a/p) = (n-a)/p` coprime to `n`, so `p` lies
   in `W(J)` = primes in `I` with some `floor(n/p)-j`, `j<=J`,
   coprime to `n`. Key estimate: `sum_{p in W(J)} 1/p <= C(J+1)`
   for `J <= log Y`. Proof: `floor(n/p) mod r` equidistributed
   over dyadic prime blocks (error `O(P Y^{-12})`, exponential
   sums; range `log P >= (log 2)Y^{3/4}` is why localization
   starts high), then Selberg upper sieve of the cofactor by
   primes `<= Y` with `G >> log Y`, giving per-`j` mass `O(1)`.
   Error accounting checks: `(sum |lambda_d|)^2 = O(Y^4)` against
   `Y^{-12}` discrepancy error is negligible after dividing by
   `P` and summing `O(Y)` dyadic blocks.
3. **Excess forced.** Fibre inside `W(2T)` costs `O(T+1)` total by
   distinctness; fibre with a missed prime has charge at most
   twice its excess (PURE finite step above). Hence
   `c0 log Y <= C(2T+1) + 2E(T)`, and `T <= b log Y` with `b`
   small gives `E(T) >= c log Y`. Upper bound by Mertens.
   Even per-prime excess `sum_p (1/p - T/a(p))_+ >> log Y`:
   multiplicity is irrelevant to the obstruction.

Scope limits, exact: written analytic theorem, not Lean-certified
(only the finite reduction is), not refereed, Suzuki input cited
not re-derived. It kills the small-excess sufficient condition
for every assignment, including optimized and mandatory-only
charges. It does not bound `M(Y)` either way.

## Remaining exact obligation

Direct target only: lower bound on selected offsets
(`M(Y) -> infinity` on primorials, or all-input divergence), or
explicit bounded-`M(Y)` subsequence. Capped prime charge
`min(H_a, T/a)` carries only `o(log Y)` of the localized mass at
`T = o(log Y)`, so no transfer through excess can work. New
information must come from selected-offset structure beyond
witness-prime accounting.

## Computation (COMPUTATIONAL, exact enclosures)

Independent scan (least-blocking-prime assignment; active-prime
assignment as upper envelope), rigorous scaled-integer enclosures,
controls: window positive/falsifier/boundary, brute-force gcd
greedy vs factor-list method at small Y, C++ core vs exact-Fraction
Python at Y=13,19,29,31.

| Y | M(Y) | qualifying mass (least) | E_{sqrt(log Y)} (least) | E/log Y | max aH_a |
|---|---|---|---|---|---|
| 13 | 0.523294 | 0.216443 | 0.061446 | 0.024 | 3.47 |
| 23 | 0.870798 | 0.642383 | 0.319653 | 0.102 | 24.29 |
| 31 | 1.047796 | 0.980384 | 0.604411 | 0.176 | 82.33 |
| 37 | 1.103642 | 1.105623 | 0.589546 | 0.163 | 107.33 |
| 41 | 1.173243 | 1.228691 | 0.717524 | 0.193 | 151.38 |
| 43 | 1.208274 | 1.331851 | 0.798053 | 0.212 | 227.30 |

Finite data only (`log Y <= 3.77`, far from asymptotic): excess is
not decaying in range and `E/log Y` is rising, consistent with
the written `E(T) >= c log Y` obstruction; it also shows the
mechanism split.
At Y=43 (least): pure delay (one prime, k=1) carries 58.0% of
excess; mixed multiplicity+delay 42.0%; pure multiplicity
(k>=2, all delays <=1) is negligible (6e-6). Delay >4 primes carry
63.9% of qualifying mass; median `aH_a` among owners with `H_a>0`
is 7.20 against allowance `T = sqrt(log 43) = 1.94`. Least vs
active assignment changes excess by only ~0.02, so excess is not
an artifact of witness choice between these two. Conclusion:
delayed acquisition is the dominant channel in range;
multiplicity excess is always delay-assisted — exactly the
channel the cofactor-window argument proves must carry
`>> log Y` excess. Multiplicity-first attacks are dead.

## Independent reduction + local countermodels (WRITTEN)

Separate attack, consistent with the obstruction: split assigned
primes into prompt (`p >= a`), delayed with small first hit
(`p < a`, first hit `d*_p <= Y`), and delayed with middle first
hit (`d*_p > Y`). Small-first-hit mass is `O(1)` (such primes
divide some `n-d`, `d <= Y`; split at `Y^3`, Mertens + product
budget). Prompt primes create excess only at owners with more
than `T` of them, forcing `log a < Y/T`. Hence
`E <= (prompt-multiplicity mass) + (delayed-middle-first-hit
mass) + O(1)`. Per-owner charge is `H_a <= (1+o(1))/log Y` by
product budget (`sum log p <= theta(Y) ~ Y`, `1/p <= log p/(Y log
Y)`), so multiplicity at one owner is never the issue; many
owners are. Abstract incidence countermodels satisfying
disjointness, product budget, qualifying range and first-hit
fiber bounds achieve `E = Theta(log Y)` in both channels
(prompt multiplicity across scales `s = log Y .. Y/T`, excess
`~1/s` per scale; delayed singletons likewise), killing every
purely local proof. The cofactor-window argument is exactly the
global primorial input those countermodels violate.
