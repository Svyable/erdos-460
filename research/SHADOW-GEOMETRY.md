# Erdős #460 — clean-room shadow geometry

Lamport/Erdős-Book pass: no literature on the first pass, shape before
vocabulary, exact spec pinned in Lean (`research/ShadowCore.lean`,
core-only, pinned toolchain `leanprover/lean4:v4.36.0`).

## Spec

Offset `0` is selected. Scanning `a = 1, …, n-1`, offset `a` is selected
iff `gcd (n-a) (n-b) = 1` for every previously selected `b`, including `0`.
`S(n) = Σ 1/a` over selected positive offsets. Alternatives: `S(n) → ∞`
for every large `n`, or an explicit unbounded sequence with `S` bounded.
All weights at the same `n`; no averages, no primorial-only divergence.

## Shape

A prime `p ∣ n-b` claimed at selected owner `b` casts a shadow ray
`{a > b : p ∣ a-b}`. A fake prime assignment can fake the rays; a genuine
greedy history cannot fake three things, each Lean-certified here:

1. **The shadow is real and ordered** (`shadow_witness`,
   `prime_shadow_dvd`): every rejection has an earlier selected owner
   `b < a` and a shared prime dividing the gap `a-b`.
2. **One ray, one point** (`residue_unique`, `anchor_block`): at most one
   selected positive offset lies in the class `n (mod p)`; if `p ∣ n`,
   none does. Selected offsets are coprime to `n`
   (`selected_coprime_anchor`); offset `1` always pays (`one_selected`).
3. **Simultaneity budget** (`simultaneous_primes_mul_dvd`,
   `large_prime_alone`): all prime divisors of `n-b` claim at the same
   owner, so two distinct ones multiply into `n-b`; a prime above
   `(n-b)/2` claims alone.

Forced points are exactly the unshadowable ones: `rough_forced` (every
prime divisor of `n-a` exceeds `a` ⇒ selected), with corollary
`upper_prime_forced` (prime `p`, `n/2 < p < n` ⇒ offset `n-p` selected).

## Falsifier / boundary controls

- Boundary `p = n/2` is not forced: at `n = 10`, offset `5` is
  anchor-blocked (`boundary_half_not_forced`); history is `{0,1,3,9}`.
- Naive "every dyadic shell pays" is false: at primorial `n = 30030`
  the selected offsets begin `0, 1, 17, 19, 23, …`, so the shell
  `(1, 17)` is empty (`primorial_shell_falsifier`).
- Checker `research/check_shadow.py` (exact, explicit raises, PASS under
  `python3` and `python3 -O`): direct greedy vs claimed-prime scan agree
  for `n < 150`; all shadow claims replayed; simultaneity on genuine
  owners for `n < 300`; computational minima `min S = 1.7192` on
  `[100,1000)` at `n = 210`, `1.9613` on `[1000,5000)` at `n = 1260`
  (computational only, no asymptotic claim).

## Exact wall

**THEOREM (finite core, Lean):** the spec-level shadow geometry above.
**FALSIFIER:** naive per-shell payment, killed at `n = 30030`.
**EXACT WALL:** shadow/residue/simultaneity are necessary conditions on a
greedy history; they do not bound how much reciprocal mass cheap owners'
rays plus the anchor ray can cover at one endpoint. The missing
implication is uniform: either a shadow-cover budget showing bounded
`S(n)` forces a covering whose CRT height exceeds `log n` (divergence),
or an explicit bounded-cost endpoint sequence realizing such a cover.
Neither is proved here; #460 remains open.

Comparison after the clean-room pass: drafts #111 (quarter-rough dyadic
blockers, cubic-band uniqueness) and #122 (per-owner quarter-rough wheel,
spacing cap) operate inside the middle band with spacing/product bounds.
This core adds the pinned spec and the spec-level constraints those
bounds presuppose; it does not strengthen their analytic content, and
clone inherits the plan, never the status.

## Certification

```
lean -DwarningAsError=true research/ShadowCore.lean   # exit 0, 12 axiom prints
python3 research/check_shadow.py && python3 -O research/check_shadow.py
```

All 12 exported theorems depend only on standard axioms
(`propext`, `Classical.choice`, `Quot.sound`); zero sorry/admit/native_decide.
Labels: Lean finite core + computational checker + written wall.
No merge, Palomar, or upstream submission.
