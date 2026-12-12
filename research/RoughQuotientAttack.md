# Rough complementary quotients: a certified finite obstruction

2026-12-11. This note describes Lean-certified finite arithmetic lemmas in
`research/OwnershipSpec.lean`, not a proof of Erdős #460. Verification command:

```
~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true research/OwnershipSpec.lean
```

## Exact hypotheses

Let `S` be the actual anchored greedy schedule at `n`, and suppose every
prime `r <= Y` divides `n` (the primorial and primorial-multiple case). A
selected positive offset `a` has both `gcd(a,n)=1` and `gcd(n-a,n)=1`.
Therefore each of `a` and `n-a`, unless equal to one, exceeds `Y`.
In particular, among offsets `0 <= a <= Y`, precisely `0` and `1` are
selected, whenever `n > 1` (the statement does not require `Y < n`).

Suppose `p,q` are coprime divisors of `n-a` and both are *near*, namely
`a <= Kp` and `a <= Kq`. Writing `n-a=pqt` with positive integer `t`, the
same-integer arithmetic forces

    t = 1 or t > Y,      a^2*t <= K^2*(n-a).

Hence, if

    K^2*n < a^2*(Y+1),

then `t=1`, i.e. `n-a=pq`. When `p,q` are prime, the translate is genuinely
semiprime. For general coprime composite `p,q`, only the exact product
identity is asserted. A third divisor `r>1` coprime to `pq` is then
impossible. All implications are certified for the actual selected owners,
not arbitrary labels or independently chosen congruences.

## Proof mechanism and exact dependencies

1. Strong induction constructs a prime factor of every integer `t>1`,
   using only the divisor-based prime definition. (`prime_factor`)
2. If `gcd(t,n)=1` and all primes up to `Y` divide `n`, then `t>1`
   implies `t>Y`. (`rough_of_coprime`)
3. The genuine greedy `Schedule` gives `gcd(a,n)=gcd(n-a,n)=1` for every
   selected positive offset. (`selected_offset_coprime`)
4. Coprimality of `p,q` supplies `pq | n-a`; the quotient `t` also divides
   `n-a`, hence is coprime to `n` and so is either one or greater than `Y`.
   (`near_pair_rough_dichotomy`)
5. The near inequalities yield `a^2 t <= K^2(n-a)`. Combining this with
   `t >= Y+1` excludes the nonunit quotient above the stated threshold.
   (`near_pair_exact_product`, `near_pair_semiprime`)

## Critical wall

This is *not* an asymptotic bound for the weighted CRT pair moment and does
not exclude a bounded-cost primorial sequence, much less every integer.
The exact-product (`t=1`) case remains, and the portion of the middle band
below `a ~ K sqrt(n/Y)` is untouched. Additionally, for arbitrary `n`, the
largest such `Y` can be tiny. A uniform theorem must avoid relying solely on
primorial roughness and still control the actual owner-assigned pair moment.

Next non-optional analytic obligation: estimate the **weighted count of actual
near co-owned pairs with `n-a=pq`**, and separately the earlier-band pairs
whose complementary quotient is `Y`-rough and greater than one. The estimates
must remain uniform for a full resolution; no independence or random-residue
heuristic is certified by this work.
