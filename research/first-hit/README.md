# Erdős #460: exact first-hit triangularity

**Status:** unconditional Lean 4.36.0 finite theorems, not the full pointwise Erdős #460 resolution. The checked file imports `research/AcquisitionFixedPoint.lean` (main source blob `8f72fe48981c6466fd41659726ad9fea33f56ea1` at parent commit `845af1dce4134112504e8f0458cb1a33a0131ea5`).

## The theorem

Let `Ledger n tau` be the existing *actual* anchored greedy acquisition ledger, including offset 0, with `tau p` the first selected owner of prime `p`. For a prime `p < n` not dividing `n`, put `r = n % p`. Then `0 < r < p`, `p | (n-r)`, and

```
tau p = r  ↔  ¬∃ q, Prime q ∧ q < p ∧ tau q < r ∧ q | (r-tau q).
```

The Lean result `first_hit_iff_no_smaller_shadow` proves the more general statement at **every** incident `r < p`, including zero. The equivalent mark form is `first_hit_iff_no_smaller_blocker`: `tau p = r` iff no prime `q < p` dividing `n-r` was acquired before `r`. If `p` is delayed then `first_hit_or_smaller_blocker` supplies a genuine smaller prime `q` with `q | (n-r)`, `tau q < r`, and `q ≤ r-tau q`.

For each prime `n/2 < p < n`, `large_prime_exact_owner` proves `tau p = n-p`, and `large_prime_greedy` transports that ownership to a selected offset of the genuine anchored scan.

The idea: if `q` has been acquired earlier and shadows the first occurrence of `p`, its prime divides the positive offset gap, which is strictly below `r < p`. Hence `q < p`. Conversely the greedy rule *must* reject a mark containing an already-acquired prime. The first-hit decision is thus triangular in prime size, although later acquisition times still depend on the full history.

## Actual-history controls and falsifiers

- `n=8`, `p=3`: first occurrence `r=2`, but `tau(3)=5` because anchor-owned `q=2` has `tau(2)=0` and `2 | (2-0)`. So "all first occurrences are accepted" is false.
- `n=13`, `p=5`: `r=3`, `tau(5)=8`, and the culprit `q=2` is a **positive** owner at `tau(2)=1`. Restricting blockers to anchor primes is false.

Independent prefix-gcd replay (not merely re-evaluating a proposed ledger): `python3 research/first-hit/check.py` and `python3 -O research/first-hit/check.py` cover every endpoint `3..1000` plus `1009,1013,1155,1386,1820,2310,30030`. Both modes check greedy/ledger equality, exact shadow ↔ first-hit equivalence, strict earlier-owner witnesses, and the large-prime endpoint.

## Reproduction and audit

```sh
mkdir -p /tmp/erdos-460-firsthit && cd /tmp/erdos-460-firsthit
cp /path/to/erdos-460/research/AcquisitionFixedPoint.lean .
cp /path/to/erdos-460/research/first-hit/FirstHitTriangle.lean .
lean -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean
LEAN_PATH="$PWD" lean -DwarningAsError=true FirstHitTriangle.lean
```

There are eight `#print axioms` checks and no custom axioms or proof escapes. Dedicated CI checks the exact PR head and tests in both Python optimization modes.

## What has *not* crossed the bridge

The full question requires either `S(n) → ∞` for **every** sufficiently large endpoint, or a single bounded full-weight sequence `n_j → ∞`. First-hit triangularity proves neither. A single small prime owner can shadow many larger prime first occurrences. Later acquisitions and selected-offset multiplicity also matter.

A concrete next target is an all-endpoint lower bound on the *weighted mass* of unshadowed first hits, with an owner-capacity inequality that prevents counting multiple primes at the same selected offset as multiple reciprocal charges. The elementary product-of-distinct-primes constraint is `∏_{p : tau(p)=b} p ≤ n-b`; its log-budget consequence can charge `log(p)/log(n)` to owner `b`. This capacity statement is explained here as a **written proposed next bridge**, not a theorem proved by this file. Even a strong average-order estimate is not enough without the same-endpoint quantifiers.
