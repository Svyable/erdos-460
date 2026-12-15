# Repeated prime labels across dyadic target blocks

## Finite target

Let `L(t) = floor(log₂ t)`. Fix positive integers `n,R,D` and a
nonnegative integer `K`. Each ticket has a prime label `q`, a target `p`,
and a nonnegative integer weight `w`. Assume

    R <= q,       R*q < p <= n,       p*w <= D*L(p).

For every fixed prime `q` and target bit bucket `m`, allow at most `K`
tickets with label `q` and `L(p)=m`. The same prime can occur in arbitrarily
many different buckets. The proposed finite theorem is

    R * sum(w) <= 32 * D * K * L(n).

The source and dedicated workflow carry the precise certification boundary.
No standard axiom beyond `propext`, `Classical.choice`, and `Quot.sound` is
allowed. Neither an analytic sieve estimate nor bounded selected reciprocal
cost is a premise of this finite bound.

This extends the single global ticket estimate in
[PR 187](https://github.com/Svyable/erdos-460/pull/187), pinned base
`1519e60791a747f89595b2ae55132aa4cf24e5dc`. A separate contemporaneous
[PR 201](https://github.com/Svyable/erdos-460/pull/201) already treats a
cap per prime across all target blocks. That global-label extension was
identified during this work and is not claimed here as new work. The
additional hypothesis relaxed here is the number of occupied target blocks.

## Elementary proof

For a fixed label `q`, put `a=L(Rq)`. Every incident target has bit bucket
`m >= a`. The total weight `f(m)` of its tickets in bucket `m` satisfies

    2^m * f(m) <= D*K*m.

There is an exact finite geometric tail estimate:

    2^a * sum_{a <= m < a+t} f(m) <= 2*D*K*(a+1).

It follows by induction on the number of buckets, retaining the linear
factor in the numerator. No infinite sum or limit interchange is needed.
Equivalently, after multiplying by a common power of two, the elementary
identity is

    sum_{i=0}^t (a+i)*2^(t-i) + (a+t+2) = (a+1)*2^(t+1).

Write `e=L(q)`. Because `R <= q`, we have `a+1 <= 2e+2 <= 4e`.
Also `Rq < 2^(a+1)`. Consequently the total weight at one label is bounded
by `16DK e/(Rq)`. The earlier finite prime-divisor budget gives

    sum_q floor(n/q)*L(q) <= n*L(n)

for distinct primes `q`. Since each incident `q <= n`,
`n <= 2q floor(n/q)`. Multiplying the per-label estimate by `nR`, summing
over the distinct labels, and cancelling `n` gives the constant 32.

## Two consequences at the same endpoint

### A maximum per owner in every target block

Choose one maximum-weight legal incident row separately for each positive
owner and each dyadic target block. Choose one of that row's actual legal
prime labels. Within a single block, two different owners cannot choose the
same label: a prime has one actual owner. Thus each `(q,block)` contains at
most one chosen ticket, although a label and its owner can recur in many
blocks. The bound above applies with `K=1`.

This supplies an unconditional global bound for the sum of these blockwise
maxima. PR 187 explicitly bounded one maximum per owner across all blocks;
the present geometric decay argument also controls the sum after taking
the maxima separately within blocks. It does not assert the sharper
block-local estimate that a localized sieve might supply.

For the real normalized weights in PR 170, let
`X=log n`, `J=floor((log X)^2)`, `Z=X^A`, and use a dyadic target block
`P<p<=2P`. Comparing real and binary logarithms gives the written bound

    sum of owner/block maxima <= 64 X log Z / (J R).

The conversion to real logarithms is written; the finite integer-scaled
inequality is the Lean target. With `R=floor(X^(1/4))` this is `o(X)`.
It requires no bounded-cost endpoint hypothesis and no localized sieve.

### Residual demand must reuse a prime heavily within one block

For an actual legal assignment, delete every fiber `(q,block)` containing
at most `K` assigned rows. The total deleted scaled mass is at most
`32DK L(n)/R`. The surviving mass is at least total mass minus that bound.

If all row slots satisfy `j<J` and `J<q`, a fixed `q` cannot occur at two
different slots of the same target `p`: it would divide the nonzero slot
difference of magnitude less than `q`. Therefore a surviving fiber has
more than `K` distinct target values in one dyadic block. In the original
application these target values are prime, by the separate target-primality
condition in the candidate supply. The Legal predicate by itself asserts
primality of the blocker label only.

Under an explicitly supplied normalized demand lower bound `cX`, any
`K=o(RJ/log Z)` deletes only `o(X)` demand. This sharpens the next required
arithmetic obstruction: repeated targets spread across many different
scales no longer suffice. A residual assigned prime must meet many target
primes inside the same scale.

## Scope and open implication

The finite theorem does not bound fibers whose within-block multiplicity
exceeds `K`. It neither creates a legal low-load assignment nor bounds every
fractional Hall deficit. The candidate supply, any optimized choice of `R`,
and the analytic treatment of the other bands retain their own hypotheses.
The conclusion is not divergence of the full anchored reciprocal sum and
not a bounded endpoint subsequence.

No historical priority claim, external registration, or certification
transfer from another branch is made.

## Independent controls

`check_dyadic_prime_reuse.py` recomputes anchored histories by direct gcd
and assigns actual eligible rows. It checks bounded per-bucket layers,
low-fiber removal, and distinct targets in heavy fibers using exact rational
arithmetic. Explicit exceptions stay active under Python optimization.

Three small controls isolate the new and indispensable hypotheses:

* At `n=31`, prime `q=2`, owned at offset 1, is legal for targets 7 and 11
  at slot zero. These occupy different bit buckets. A cap of one per bucket
  permits both, although a global cap of one per prime does not.
* At `n=29`, the same label and owner serve targets 11 and 13 in one bucket.
  A cap of one must classify that fiber as heavy.
* At `n=13`, duplicating the legal `(p,j,q)=(5,0,2)` ticket 241 times defeats
  the cap-one bound: `241*(2/5)>32*L(13)=96`. This is a repeated-ticket
  falsifier, not a claim of 241 distinct genuine demands.

A separately labeled synthetic family occupies 59 dyadic target buckets
with the same prime label. It tests the arithmetic inequality only and is
not asserted to be a greedy history. Empty families are included.

## Reproduction

    bash research/check-dyadic-prime-reuse.sh

The dedicated gate must compile the exact source twice, audit each named
declaration, and run both normal and optimized independent controls. It
uses Lean 4.36.0 and the pinned core-only parent dependency closure.
