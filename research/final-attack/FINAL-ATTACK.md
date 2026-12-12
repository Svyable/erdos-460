# Erdős #460 — final attack: exact missing implication

## Verdict

**EXACT MISSING IMPLICATION.** Neither divergence nor a bounded subsequence is
proved here. The finite greedy-history core is Lean-certified; the analytic
aggregate step remains open.

## Exact model

Offset `0` is selected. For `n ≥ 2`, scan `a = 1, ..., n-1` in increasing
order and select `a` iff

```text
gcd(n-a, n-b) = 1
```

for every previously selected `b`, including `0`. Let `B(n)` be the positive
selected offsets and

```text
S(n) = Σ_{a∈B(n)} 1/a.
```

The alternatives are `S(n) → ∞` uniformly for all large `n`, or an explicit
unbounded sequence `n_j` with `S(n_j) ≤ C`.

## What the scan order forces

The Lean file `FinalAttackCore.lean` formalizes the scan directly and proves:

1. **Pairwise coprimality.** Selected endpoint values `n-b` are pairwise
   coprime.
2. **Rejected witness.** Every rejected `a` has an earlier selected `b<a`
   with `gcd(n-a,n-b)>1`; that gcd divides the gap `a-b`.
3. **Bundle freshness.** Every nontrivial divisor `d` of a selected endpoint
   value `n-b` is new: no earlier selected endpoint value is divisible by
   `d`. An owner therefore claims the whole divisor bundle of `n-b`, not one
   conveniently chosen prime blocker.
4. **Owner AP blocking.** If `b` is selected, `d>1`, `d∣n-b`, and `d∣a-b`
   with `b<a<n`, then `a` is rejected.
5. **Gap coprimality.** For selected `b<c<n`, `gcd(c-b,n-b)=1` and
   `gcd(c-b,n-c)=1`.
6. **Rough forcing.** If every nontrivial divisor `d` of `n-a` satisfies
   `d>a` and `d∤n`, then `a` is selected. Prime endpoint values not dividing
   `n` are the basic case.
7. **Prime partition.** Every prime `q≤n` divides exactly one selected
   endpoint value. Existence is forced at offset `n-q` (endpoint value `q`);
   uniqueness is pairwise coprimality. Hence selected bundles partition the
   primes up to `n`: none unclaimed, none claimed twice.
8. **Controls.** `sel 10 10 = [0,1,3,9]`, offset `5` is blocked at the
   boundary divisor `d=a=5` by the anchor, and `sel 2 2=[0,1]`.

`FiniteCore.lean` adds the exact realization characterization: a set agrees
with the greedy prefix iff it contains `0`, selected endpoint values are
pairwise coprime, and every non-selected offset is blocked by an earlier
selected offset. It also proves acceptance iff coprimality to the product of
selected endpoint values, `gcd(n-a,n-b)=gcd(n-a,a-b)`, and that a finite
prefix is determined by `n mod d` for `1≤d≤N`.

Equivalently, writing prime bundles only for readability,

```text
[1,n) ⊆ B(n) ∪ ⋃_{b∈{0}∪B(n)} ⋃_{p∣n-b} {a : b<a<n, a≡b (mod p)},
```

with maximality/freshness: a positive offset is selected iff no earlier
bundle covers it, and when selected it claims every prime divisor of `n-a`
simultaneously. A fake prime-blocker assignment can choose one prime per
owner and reuse a cheap cover at every scale; an actual history cannot choose
the bundle, cannot claim an already-claimed divisor, and cannot skip an
uncovered offset.

## Comparison with drafts #111, #122, and #148

Draft #148 (`af54ed294ae8482d5b9d17d30081fdd7accdaa14`) pins the greedy spec
and shadow/residue/simultaneity constraints. This stacked pass instead defines
the scan recursively, proves bundle freshness for arbitrary nontrivial
divisors, gap coprimality, owner AP blocking, and isolates dyadic window
drift as the aggregate flip. It inherits #148's plan/spec discipline, not its
proof status for the new theorems.

Draft #111 (`4f3bfa490424ed1583428e233284e1d6a54e70de`) certifies
quarter-rough dyadic blockers and cubic-band predecessor uniqueness. Draft
#122 (`5b675c136e17baf956dd2b83e941c60b3bca85b7`) certifies per-owner
quarter-rough wheel spacing: rejected rows on one owner are at least `12`
apart in its band, with witness-prime product constraints.

The bundle-freshness/maximal-cover formulation sees the all-scale constraint
those local bounds miss: every divisor is claimed once, the whole bundle is
claimed at selection, and uncovered offsets are mandatory. It does **not**
by itself bound aggregate reuse of the same claimed primes across dyadic
scales. Spacing/product bounds limit rows per owner in a band; they do not
yet prove that enough new bundles, or enough selected reciprocal weight,
must appear across windows. That aggregate step is the wall.

## Exact flip lemma

For dyadic block reciprocal weight

```text
R_k(n) = Σ_{a∈B(n), 2^k ≤ a < 2^(k+1)} 1/a,
```

prove a uniform window bound with cross-window charging: there are `c>0`,
`k0`, and a potential `Φ_k` built from used primes, with total drop at most
`(c/2) log log n` over the summed range, such that for all large `n` and `k0≤k≤(1/2)log_2 n`,

```text
R_k(n) + ΔΦ_k ≥ c/k.
```

Summing gives `S(n) ≥ c log log n - O(1)`, hence divergence. Equivalently, a
bounded-`S` history must cover almost all of most dyadic windows by earlier
owner residue classes of small total reciprocal cost, at every scale
simultaneously, while respecting bundle freshness and prime partition.

Why capacity alone cannot close: one owner bundle covers harmonic mass
`≲ (Σ_{p∣n-b}1/p) log n`; summing over owners with prime partition gives
`≈(log n)(log log n)` capacity against `log n` demand — an overcount by
`log log n`. One early owner is genuinely powerful (e.g. `b=1` with `n-1`
divisible by all small primes blocks most of every window). The contradiction,
if any, is overlap/residue alignment across scales, not capacity.

Two falsifiers discipline the lemma:

- **Representative delay is unbounded.** Prime `3` at `n=14` is first claimed
  at owner `b=5>p`; prime `97` at `n=9408` is first claimed only at
  `b=9311=n-97`. Per-prime freshness at comparable offset is false; any delay
  bound must be aggregate.
- **Small windows can be empty.** `n=11550` has no selected offset in
  `[2,8)`. Fixed-window drift is false; the potential/cross-window charge is
  essential. A rough-count argument in window `k` also has sieve parameter
  `s≈1` (interval length comparable to sifting limit), below the lower-bound
  sieve threshold, so it is not a fundamental-lemma corollary.

A sharper survivor formulation of the same wall: for dyadic `A≤n/2`, let
`R_A` count offsets in `[A,2A)` not blocked before the block, `B_A` selected
offsets in the block, and `Q_A` primes `<A` first claimed inside the block.
Exact counting gives

```text
R_A/A ≤ 2 Σ_{b∈B_A}1/b + 2 Σ_{q∈Q_A}1/q.
```

The missing implication can therefore be stated as uniform survivor mass
`R_A ≥ cA/log A` with at least half of survivors selected, for
`(log n)^2≤A≤√n`; summing dyadically gives divergence. A bounded history
must instead make survivors sparse at most scales, or let in-block hubs block
most survivors by supplying many new small primes — which then raises the
used-prime density later. Height accounting is exact: primes claimed by a
finite owner set `B` satisfy `∏q ≤ ∏_{b∈B}(n-b)≤n^{|B|}`; in particular
anchor/`b=1` CRT control of all primes `≤T` forces `T=O(log n)`, leaving the
tail untouched. Primorial computation is consistent with growth, not bounded
convergence: `S(9699690)≈2.283146` (computational only).

The negative flip is equally exact: construct unbounded `n_j` with full
`S(n_j)=Σ_k R_k(n_j)` bounded, accounting for CRT height and the entire
tail. A bounded forced subset, bounded truncation, average, or
primorial-only divergence settles neither alternative.

## Evidence labels

- **Lean:** `FinalAttackCore.lean` and `FiniteCore.lean`, core-only Lean
  `v4.36.0`, `-DwarningAsError=true`, exit `0`, no
  `sorry`/`admit`/`native_decide`. Fifteen printed axiom rows, all subsets of
  `{propext, Classical.choice, Quot.sound}`.
- **Computational:** `check_final_attack.py` passes under `python3` and
  `python3 -O`: 318,670 finite theorem/control cases for `n≤300`, claimed-prime
  model checked against direct gcd histories for `n≤200`. Data only:
  `S(10000)≈2.475848`, `S(30030)≈2.068504`.
- **Written/open:** bundle-cover reformulation and window-drift flip lemma.
  No divergence, bounded subsequence, novelty, or submission claim.

## Repro

```bash
elan run leanprover/lean4:v4.36.0 lean -DwarningAsError=true \
  research/final-attack/FinalAttackCore.lean
elan run leanprover/lean4:v4.36.0 lean -DwarningAsError=true \
  research/final-attack/FiniteCore.lean
python3 research/final-attack/check_final_attack.py
python3 -O research/final-attack/check_final_attack.py
```
