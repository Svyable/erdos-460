# Erdős #460 — clean-room exact prime-window classification

**Result: PROOF (finite, unconditional).** This is **not** a proof of
pointwise reciprocal divergence, and not a bounded-sequence construction.
The proof was derived from the strict anchored rule before comparing with
existing drafts. Formal source pinned at `Svyable/erdos-460` main
`f1f50e81bb4cd59aa74103974ea60395b4770859`.

## 1. Exact model and theorem

For each integer `n>=2`, select offset `0`. For `a=1,...,n-1`, select
`a` precisely when `gcd(n-a,n-b)=1` for every earlier selected `b`.
The selected positive offsets are charged `1/a`; `a=n` is excluded.
The Lean `Run n a` is this precise recursive anchored rule; its theorem
`run_schedule` verifies that each nonselected offset has a genuine
previously selected prime-divisor witness.

Let `Y>=2`, and assume **every prime p<=Y divides n**. For every prime
`q` satisfying `Y<q<=3Y` and `q<n`, the exact equivalence is

    q is selected
      IFF q does not divide n AND
          there is no prime p>Y with p|(n-1) and q=2p+1.

This is `canonical_prime_window_iff`, proved in pure Lean 4.36.0 with
`import Init` only. In particular, EVERY prime `q` in
`(Y,2Y+1]` with `q∤n` is selected (`first_prime_window_forced`).
The exceptional `p,2p+1` are *both prime*, but there is no claim
that infinitely many such pairs exist. The theorem is valid for all
`n`, not just primorials, satisfying its explicit prime-prefix input.

### Proof (exact, independent of greedy-history relaxation)

For any selected `b>=2`, the anchor forbids a prime factor of `b`
that also divides `n`. Since all primes `<=Y` divide `n`, every
selected `b>=2` must have `b>Y`. Because `2|n`, every selected
positive `b` is odd. Similarly each prime `q>Y` is odd.

Suppose `q∤n` is rejected. Its **actual greedy history** supplies an
earlier selected `b<q` and a prime factor `p` of both `n-q` and
`n-b`. If `p<=Y` then `p|n` and `p|(n-q)`, so `p|q`; since q is
prime this implies p=q, contrary to p<=Y<q. Thus **p>Y** and odd.
The anchor `b=0` cannot be the owner, since `q∤n`.

If `b>=2`, then b is odd and b>Y. The positive gap `q-b` is even
and strictly less than `2Y`. But it is divisible by odd `p>Y`;
a positive even multiple of such p is at least `2p>2Y`, a
contradiction. Consequently **b=1 is the sole possible owner**.
Now `q-1` is even, below `3Y`, and divisible by odd p>Y. It must
be exactly `2p`, so `q=2p+1`. Because `b=1` owns p, `p|(n-1)`.

Conversely, if prime p>Y divides `n-1` and `q=2p+1`, then p divides
both `n-q` and `n-1`, and the genuinely selected offset 1 rejects
q. If `q|n`, the anchor rejects it. Those are the **only** possible
reasons for rejection. This proves the equivalence in both directions.

The proof eliminates ALL positive selected owners `b>=2` from this
window; it does not merely bound owner spacing or products of labels.

## 2. Fixed-prefix CRT sanity check

For a fixed `D<n`, the anchored selection through offset D depends
only on the residues `n mod p` for primes `p<=D` — equivalently
`n mod P(D)`, where `P(D)=prod_{p<=D}p`. Indeed, any shared prime
factor of `n-a` and `n-b`, `0<=b<a<=D`, divides `a-b<=D`; all
such collisions are therefore decided by residues modulo these
primes. An induction on the actual scan establishes identical
prefixes whenever two endpoints greater than D have the same
residues. The checker confirms 500 such comparisons. This finite
periodicity does **not** give a bounded full reciprocal sum: CRT
moduli grow and the selected tail after D remains unrestricted.

## 3. Falsification, exact scope, and boundary

**Sharp failure beyond 3Y (genuine scan, Lean-certified):** for
`Y=10`, `n=2520` is divisible by every prime <=10.
`b=11` is selected, and `q=37` is prime, does not divide 2520,
and lies in `(3Y,4Y]`. It has no owner-1 exception
(`(q-1)/2=18` is composite and does not divide 2519).
Nevertheless `13` divides both `2520-11=2509` and
`2520-37=2483`. Therefore the *actual selected* owner 11 rejects
37. `fourY_extension_falsifier` proves this directly in Lean.
An independent exhaustive checker found this as the first witness
among all `n<=2520` and eligible Y (then necessarily Y<=12).
No assertion is made about unrestricted minimality at larger n.

**Owner-one reuse inside the certified window (genuine scan,
Lean-certified):** take `Y=20`, `P(Y)=9699690`, and

    n = 595*P(Y) = 5771315550,
    n mod 23 = n mod 29 = 1.

In the strict anchored prefix to offset 60, the selected offsets are
`0,1,23,29,31,37,41,43,53`. Offset 1 owns both prime factors
`23,29` of `n-1`. It rejects **two distinct prime offsets**
`47=1+2*23` and `59=1+2*29` with genuine common divisors.
The Lean theorem `crt_two_prime_offsets_rejected` certifies both
rejections for the recursively defined schedule. This falsifies any
attempt to infer “at most one rejected prime per early owner” from
the clean-room classification. The prefix reciprocal sum
`1.203760093...` is a **truncated** value, NOT an upper bound on
S(n) or evidence of a bounded subsequence.

## 4. Comparison after the first pass — drafts #111 and #122

- PR #111 at `4f3bfa490424ed1583428e233284e1d6a54e70de`
  studies quarter-rough rejections, owner b and factor p via
  `a=b+2p`, for the higher band above 3Y, with a cubic-band
  uniqueness claim. It does not assert the all-prime-offset
  **if-and-only-if classification in (Y,3Y]**.
- PR #122 at `5b675c136e17baf956dd2b83e941c60b3bca85b7`
  certifies owner-wheel spacing and cofactor restrictions above 3Y;
  its 19-primorial owner 31 blocks offsets 89 and 149. The present
  prime-window theorem uses the same underlying difference parity,
  but rules out *every* b>=2 owner on the lower window and gives
  exactly the surviving owner-1 Sophie-Germain condition, regardless
  of any quarter-rough threshold or cubic cutoff. The CRT witness
  shows the surviving owner 1 can still block multiple offsets.

This is **complementary finite rigidity**, not a claim of greater
asymptotic leverage than the quarter-rough wheel or novelty priority.

## 5. Exact missing implication

The theorem only controls a first window of size O(Y). Even for
`n=P(Y)`, where every prime q>Y fails to divide n, its forced
prime-reciprocal mass on `(Y,2Y]` is of order `1/log Y` by the
standard prime harmonic estimate — it tends to **zero**, not
infinity. This observation is **written analytic background only**,
not used by or formally proved in Lean.

To resolve Erdős #460 positively one still needs an all-n **multiscale,
same-endpoint** lower bound for the complete selected cost, controlling
prime rejections by owners beyond 3Y (including odd n and endpoints
without a large prime-loaded prefix). Alternatively, refutation needs
an explicit increasing sequence with bounded **complete** anchored
cost, including its full reciprocal tail after every prescribed CRT
prefix. Neither implication is provided by this theorem.

## 6. Verification

    lean -DwarningAsError=true research/CleanRoomPrimeWindow.lean
    python3 research/check_cleanroom_prime_window.py
    python3 -O research/check_cleanroom_prime_window.py

The Lean proof uses no sorry/admit/custom axioms; all `#print axioms`
are in `{propext, Classical.choice, Quot.sound}`. The checker uses
only exact integer gcd/divisibility and exact rational prefix
arithmetic, and checks both positive and falsifying genuine histories.
