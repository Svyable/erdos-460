# Prime-frontier rigidity for the zero-anchored greedy scan

**Target:** Erdős #460, zero-included offset convention, positive
offsets `1 <= a < n`. The full pointwise divergence question is open.
**Source pin:** Svyable/erdos-460 `main` at
`845af1dce4134112504e8f0458cb1a33a0131ea5`.

## Exact finite theorem

Let `A` satisfy `Erdos460.Greedy true n A`, where the set
contains translated integers `m=n-a`.

* **Forward (already known):** If every prime `q <= D` divides
  `n`, then no offset `2 <= a <= D < n` can be selected: offset
  zero blocks it through a common factor.
* **Reverse (new bridge):** If no offset `2 <= a <= D < n` was selected,
  **every prime `q <= D` divides `n`**.
* **First uncovered prime:** If `p<n` is prime, `p ∤ n`, and all
  primes below `p` divide `n`, then offset `p` is selected and
  no `2 <= a < p` is selected. This is proved through the
  already-accepted `Rough` / `rough_forced` predicate.

The reverse uses strong induction on primes: if `p` were the first
prime not dividing `n`, then any prime factor of `n-p` smaller
than or equal to `p` would contradict either minimality or
`p ∤ n`. Thus `n-p` is `p`-rough and forced into `A`.

Equivalently (an elementary arithmetic corollary on paper), a
singleton positive prefix through `D` forces the squarefree
primorial `P(D) = ∏_{q<=D, q prime} q` to divide `n`.
Consequently `n >= P(D)`, so pure anchor suppression cannot last
to a power-size cutoff in `n`. This does **not** bound blocking
by previously selected positive owners.

## Falsifiers and boundaries

* `n=30`, first missing prime `p=7`: offset 1 and offset 7
  are selected, offsets 2 through 6 absent.
* If the initial zero anchor is omitted, `n=6` accepts offset 2
  (translates 5 and 4 are coprime); the missing prime is 5.
* The condition `D<n` is load-bearing: at `n=2, D=3`,
  all offsets in 2..3 lie outside the truncated scan, but
  `3 ∤ 2`.

The independent original-gcd checker replays every `n` from
2 through 600, all `0 <= D < n`, and the boundary controls.
Normal and optimized Python checks both run with guards that
cannot be disabled by `-O`.

## Reproduce and status

```bash
bash research/prime-frontier/check.sh
```

This builds `Finite`, compiles `PrimeFrontier.lean` with fatal
warnings, checks all named transitive axiom reports against
`{propext, Classical.choice, Quot.sound}`, rejects proof escapes,
and runs both independent arithmetic replays.

**Scope:** finite unconditional structural theorem; no analytic
divergence, bounded subsequence, historical-priority assertion,
Palomar submission, or solution-status claim.

## Remaining exact implication

Prove, uniformly in the **same endpoint n**, that the rough-forced
offsets together with the compulsory later positive-owner history
have unbounded harmonic weight, or construct an explicit unbounded
sequence of endpoints with bounded complete weight. This theorem
alone only rules out anchor-only suppression longer than the
primorial-height budget.
