# Erdős 460(iii): the bounded-subsequence direction

2026-12-16. Internal research note plus one Lean module. **Nothing here refutes or
proves FC's `erdos_460.parts.iii`.** Under the repository rule, only a full unconditional
Lean proof of the exact FC statement would count. This folder records why the
bounded-subsequence construction fails and where it fails.

## The question

FC's rough sum is `roughSum true n = ∑ 1/a` over `0 < a < n` with no prime `p ≤ a`
dividing `n − a` (every such `a` is forced, see `Erdos460.Chojecki.roughSum_eq_chojecki`).
Refuting (iii) means finding `n_k → ∞` with `roughSum true n_k` bounded. By the tail
lemma (thread "Lean tail lemma", folder `tail/`), the part with `a ≥ n^ε` is
`O(1 + log(1/ε))` uniformly, so the construction has to keep the part below `n^ε` bounded.

## Route tried

Choose the residues of `n` modulo the primes `p ≤ z` (one class `r_p` each), glue them by CRT,
and pick them to kill as many rough offsets as possible: Sven's step 4, starting from
`n ≡ 12 (mod 30030)`, which kills the whole band `[14, 28)`. Measure the leftover weight at
every scale against the exact probability baseline (Sven's step 3): residues modulo primes
`p > z` independent and uniform.

## What the numerics show

Model value `E_r(D) = ∑_{2 ≤ a ≤ D} (1/a) · [a avoids r_p for all p ≤ min(a, z)] ·
∏_{z < p ≤ a} (1 − 1/p)`, computed exactly for **every** residue `r mod z#` by an
axis-by-axis transform (`gain.c`, `gainf.c`; `D = 2·10⁷`, output `gain-table.txt`).
"Gain" is mean over residues minus minimum over residues.

| z | z# | best residue | min E_r | primorial r = 0 | r = 12 | gain | gain − e^{−γ} log log z |
|---|---|---|---|---|---|---|---|
| 5 | 30 | 0 | 1.2560 | 1.2560 | 1.3166 | 0.4746 | 0.207 |
| 7 | 210 | 0 | 1.1770 | 1.1770 | 1.3250 | 0.5535 | 0.179 |
| 11 | 2310 | 0 | 1.1273 | 1.1273 | 1.3284 | 0.6033 | 0.112 |
| 13 | 30030 | 0 | 1.0843 | 1.0843 | 1.3217 | 0.6463 | 0.117 |
| 17 | 510510 | 390390 | 1.0456 | 1.0515 | 1.3098 | 0.6850 | 0.100 |
| 19 | 9699690 | 6516510 | 1.0056 | 1.0218 | 1.2980 | 0.7250 | 0.119 |
| 23 | 223092870 | 181110930 | 0.9839 | 0.9972 | 1.2862 | 0.7467 | 0.109 |

1. **Over every residue mod 13#, the primorial class `n ≡ 0` gives the smallest weighted sum.**
   The 17#, 19# and 23# optima are still `≡ 0` modulo every prime up to 13 and only move
   the residues of the top primes.
2. **`n ≡ 12 (mod 30030)` saves weight on `[14, 28)` but pays more on `[4, 16)`**
   (`bands-13.txt`): it leaves `a = 5`, `7`, `11` and others alive. Net it is worse than the
   primorial class by 0.24. Killing a band moves the weight to earlier offsets.
3. **The residue choice changes nothing above about `z³`.** Band by band (`bands-19.txt`),
   every residue gives the mean weight to four decimals from `[2^11, 2^12)` on.
4. **The gain grows like `e^{−γ} log log z + 0.11`.** The last column is flat.

On real integers the model is accurate: the greedy scan (`greedy.c`, checked against
NUMERICS.md and against Chojecki's formula for every `n`) gives rough sum 2.0141 at
`n = 6516510` (model 1 + 1.006 at a slightly larger cutoff). Along the best class
`n ≡ 6516510 (mod 19#)` the rough sum keeps rising, from 2.014 to about 2.16 at
`n ≈ 2.2·10⁸` (`greedy-opt19.txt`); its proper sum is 0.31 to 0.39, higher than the
primorial multiples' 0.22 to 0.35 (`greedy-prim19.txt`).

## The obstruction

Write `w_a = (1/a) ∏_{p ≤ a}(1 − 1/p) ~ e^{−γ}/(a log a)`.

* Residues modulo the primes up to `z` are all CRT controls. Since `z# ≤ n`, `z ≤ (1 + o(1)) log n`.
* In the model, the most any residue choice can save is
  `G(z) = e^{−γ} log log z + O(1)`. Upper bound: the fundamental lemma of the sieve
  (one class per prime) makes the small-prime survival density in every block beyond
  `z^s` equal to `∏_{p ≤ z}(1 − 1/p)(1 + O(e^{−s}))`, so only offsets below `z^s` can be
  moved, worth `e^{−γ}(log log z + log s)`. Lower bound: the primorial class. The table
  matches with constant ≈ 0.11.
* So the best CRT-built `n` still has model weight
  `e^{−γ}(log log n^ε − log log z) − O(1) ≥ e^{−γ}(log log n − log log log n) − O(1)` below
  `n^ε`. This tends to infinity.
* Choosing the best `n` among the ~`n/z#` candidates in a class does not help. A band
  `[X, 2X]` with survivor count far below its mean `~ X/log X` has model probability about
  `exp(−cX/log X)`, so searching `n` values can only empty bands with
  `X ≲ log n · log log n`. That is the same polylog scale as CRT.

**Exact obstruction.** A bounded rough subsequence needs real `n` to beat the independent
model on the primes between `log n` and `n^ε`. That is, for a positive proportion of scales
`X` between `(log n)^C` and `n^ε` (measured in `log log X`), the interval
`[n − 2X, n − X]` would need `o(X/log X)` integers whose least prime factor exceeds their
distance to `n`. This is a short-interval rough-number deficit at every scale. It
contradicts the Hardy–Littlewood/Cramér heuristics and is far stronger than any known
irregularity (Maier's method moves short-interval counts by constant factors, not to zero).
The divergence side (`shortrange/`) needs the matching lower bound, short-interval rough
numbers near every `n`. Linear sieves cannot give it (sifting limit equal to the interval
length, `s = 1 < 2`). Both directions meet at the same wall: rough numbers in
`[n − 2X, n − X]` for `(log n)^C ≤ X ≤ n^ε`.

## Lean (`Bounded/PeriodRigidity.lean`)

A separate Lake project in this folder, Mathlib only (same pinned Mathlib `fc4f59e` and
Lean v4.36.0 as the root). Compiles with `-DwarningAsError=true`. All six theorems below
depend only on `propext`, `Classical.choice` and `Quot.sound` (`Bounded/Audit.lean`,
`audit_axioms.py`). No `sorry`, `native_decide` or custom axioms. It proves the elementary half of the obstruction, with no
analytic input:

* `card_avoids_range`, `card_avoids_window`: for any finite set `S` of primes with product
  `M` and **any** residue choice, every window of `M` consecutive integers contains exactly
  `∏_{p∈S}(p − 1)` integers avoiding the chosen classes.
* `weighted_lower`, `weighted_upper`: for a nonnegative antitone weight, the weighted avoider
  sum over `k` whole periods is squeezed between `C/M` times the weight shifted one period
  right and one period left.
* `residue_choice_gain_le`: two residue choices change the weighted avoider sum over
  `[x + M, x + M + kM)` by at most `(C/M) · ∑_{x ≤ a < x + 2M} w a`, uniformly in `k`.
* Kernel-checked examples: `n ≡ 12 (mod 30030)` kills `[14, 28)`, and windows of 30 have
  exactly 8 avoiders for two different residue choices.
* `rough_avoids`: every rough offset `a ≥ z` (FC's `¬ Proper n a`) avoids the residues of
  `n` modulo the primes up to `z`.

The step from "two periods" (`2·z#`) down to `z^s` is the fundamental lemma. It is not in
this module.

## Reproduce

```bash
bash check.sh   # Lean build + axiom audit
gcc -O2 -o gain gain.c -lm && ./gain 13 20000000
gcc -O2 -o gainf gainf.c -lm && ./gainf 23 20000000   # ~1 GB RAM
gcc -O2 -o bands bands.c -lm && ./bands 19 20000000 0 6516510 12
gcc -O2 -o greedy greedy.c -lm && ./greedy 230000000 6516510 9699690
```
