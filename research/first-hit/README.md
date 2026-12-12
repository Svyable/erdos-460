# Erdős #460: exact first-hit triangularity

**Status:** unconditional Lean 4.36.0 finite theorems, not the full pointwise Erdős #460 resolution. The checked file imports `research/AcquisitionFixedPoint.lean` (main source blob `8f72fe48981c6466fd41659726ad9fea33f56ea1` at parent commit `845af1dce4134112504e8f0458cb1a33a0131ea5`).

## The theorem

Let `Ledger n tau` be the existing *actual* anchored greedy acquisition ledger, including offset 0, with `tau p` the first selected owner of prime `p`. For a prime `p < n` not dividing `n`, put `r = n % p`. Then `0 < r < p`, `p | (n-r)`, and

```
tau p = r  ↔  ¬∃ q, Prime q ∧ q < p ∧ tau q < r ∧ q | (r-tau q).
```

The Lean result `first_hit_iff_no_smaller_shadow` proves the more general statement at **every** incident `r < p`, including zero. The equivalent mark form is `first_hit_iff_no_smaller_blocker`: `tau p = r` iff no prime `q < p` dividing `n-r` was acquired before `r`. If `p` is delayed then `first_hit_or_smaller_blocker` supplies a genuine smaller prime `q` with `q | (n-r)`, `tau q < r`, and `q ≤ r-tau q`.

For each prime `n/2 < p < n`, `large_prime_exact_owner` proves `tau p = n-p`, and `large_prime_greedy` transports that ownership to a selected offset of the genuine anchored scan.

**New capacity theorem.** `coprime_distinct_primes` proves the coprimality of two distinct primes directly from the repository's elementary prime predicate. `coowned_prime_product_le` then proves that if both primes are owned at offset `b`, necessarily `p*q ≤ n-b`. The certified `product_large_prime_owners_injective` gives the contrapositive: if `n < p*q`, two distinct prime owners cannot coincide. In particular any two primes above `sqrt(n)` have **distinct** acquisition offsets. This removes *all multiple-owner overcounting* for first-hit primes above the square-root cutoff.

A **written finite-sum corollary** (its sum/Finset adapter is not part of this module) is

```
S(n) ≥ ∑_{sqrt(n)<p<n, p prime, p∤n, tau(p)=n%p} 1/(n%p).
```

Indeed every summand is a genuine selected positive offset, and the certified product bound makes those offsets distinct. The exact missing implication is an all-endpoint lower bound forcing this **unshadowed large-prime reciprocal mass** to grow, or a separate mechanism showing that delayed acquisitions compensate. The inequality is unconditional; growth of its right-hand side is **not** proved.

The idea: if `q` has been acquired earlier and shadows the first occurrence of `p`, its prime divides the positive offset gap, which is strictly below `r < p`. Hence `q < p`. Conversely the greedy rule *must* reject a mark containing an already-acquired prime. The first-hit decision is thus triangular in prime size, although later acquisition times still depend on the full history.

## Actual-history controls and falsifiers

- `n=8`, `p=3`: first occurrence `r=2`, but `tau(3)=5` because anchor-owned `q=2` has `tau(2)=0` and `2 | (2-0)`. So "all first occurrences are accepted" is false.
- `n=13`, `p=5`: `r=3`, `tau(5)=8`, and the culprit `q=2` is a **positive** owner at `tau(2)=1`. Restricting blockers to anchor primes is false.

Independent prefix-gcd replay (not merely re-evaluating a proposed ledger): `python3 research/first-hit/check.py` and `python3 -O research/first-hit/check.py` cover every endpoint `3..1000` plus `1009,1013,1155,1386,1820,2310,30030`. Both modes check greedy/ledger equality, exact shadow ↔ first-hit equivalence, strict earlier-owner witnesses, the co-owned prime product restriction, and the large-prime endpoint.

## Reproduction and audit

```sh
mkdir -p /tmp/erdos-460-firsthit && cd /tmp/erdos-460-firsthit
cp /path/to/erdos-460/research/AcquisitionFixedPoint.lean .
cp /path/to/erdos-460/research/first-hit/FirstHitTriangle.lean .
lean -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean
LEAN_PATH="$PWD" lean -DwarningAsError=true FirstHitTriangle.lean
```

There are eleven `#print axioms` checks and no custom axioms or proof escapes. Dedicated CI checks the exact PR head and tests in both Python optimization modes.

## What has *not* crossed the bridge

The full question requires either `S(n) → ∞` for **every** sufficiently large endpoint, or a single bounded full-weight sequence `n_j → ∞`. First-hit triangularity proves neither. A single small prime owner can shadow many larger prime first occurrences. Later acquisitions and selected-offset multiplicity also matter.

A concrete next target is a same-endpoint lower bound for the **unshadowed first-hit prime sum above sqrt(n)** displayed above. The pairwise product-capacity step is Lean-certified here; the arbitrary finite-product budget `∏_{p : tau(p)=b} p ≤ n-b` and its logarithmic mass-transfer formalization remain separate targets. If the large-prime first-hit sum itself is bounded along some sequence, one must also charge delayed primes and their later owners. Average order cannot replace the all-endpoint quantifiers.
