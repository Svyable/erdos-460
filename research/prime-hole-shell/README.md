# Erdős #460: the prime-hole obstruction to a restricted shell flip

**Verdict:** unconditional exact finite theorem and a written classical
asymptotic falsifier of a proposed intermediate shell lemma. **Not** a proof
or counterexample to pointwise divergence of the complete Erdős #460 sum.

**Pinned baseline:** `Svyable/erdos-460` main
`845af1dce4134112504e8f0458cb1a33a0131ea5` (Lean 4.36.0).
The bridge under test is the *conditional* restricted shell lemma in draft
[#233](https://github.com/Svyable/erdos-460/pull/233).

## Exact definition, original anchored scan

Fix integer `n >= 2`. Offset zero is already selected. Scan
`a = 1,...,n-1`, selecting `a` iff
`gcd(n-a,n-b)=1` for **every earlier selected** `b` including zero.
The target is `S(n) = sum_{selected 0<a<n} 1/a`.

Take `T>=8`, let `P(T)` be the product of *every* prime `p<=T`
except 3, and choose `c(T) in {1,2}` so that
`n(T) = c(T) P(T) = 2 (mod 3)`.
Consequently every prime `p<=T` except 3 divides `n(T)`, but
`3` does not, and the initial prime anchor cutoff `z(n(T))` in #233
is **exactly 2**. The construction is an actual integer endpoint, not a
free owner assignment or truncated hypothetical history.

### Finite prime-hole theorem

For **all** `1<=a<=T<n(T)`, under the actual anchored strict greedy rule,

`a is selected  <=>  a=3^k for some k>=0`.

The proof is history-independent:

1. If any `p != 3` divides `a<=T`, then `p<=T` and `p|n`; the
   anchor zero rejects `a`. Therefore every selected `a` is a
   power of 3 (unique factorization).
2. For `a=3^k<=T`, `gcd(n,a)=1`. More strongly, **every** prime
   `p<=T` fails to divide `n-a`: for `p != 3`, `p|n` but `p ∤ a`;
   for `p=3`, `n-a=2 (mod 3)` when `k>=1`, and
   `n-1=1 (mod 3)` when `k=0`.
   Thus `n-a` is `T`-rough, and `a` is forced into the actual scan
   regardless of all previous choices.

The finite Lean module `PrimeHoleShell.lean` explicitly imports
`Finite` and uses its original `Greedy true`, `Rough`, and
`rough_forced` predicates. It contains the proof of
`selected_iff_power`, alongside the two directions and the prime
factor characterization. Certification depends on the **exact-head
build and axiom audit**; never infer it from a theoretical proof.

## Failure of the proposed restricted dyadic shell lemma

For dyadic `A` satisfying `4A<=T`, define

`s_n(A) = sum_{selected A<a<=2A} 1/a`,

`u_n(A) = product_{p<=2A, p acquired at or before 2A} (1-1/p)`.

On our exact endpoint `n(T)`, no selected offset through T acquires
the prime 3, while the anchor acquires every other prime <= T.
Consequently

`u_n(A) = product_{p<=2A, p!=3} (1-1/p)`,
`u_n(2A) = product_{p<=4A, p!=3} (1-1/p)`.

Every dyadic shell has at most one power of three, hence
`0<=s_n(A)<=1/A`. Mertens' product theorem (classical, written
step, **not yet Lean formalized**) gives
`u_n(A) ~ (3/2)*exp(-EulerGamma)/log(2A)`. Therefore
`s_n(A)/u_n(A)->0` and
`(u_n(A)-u_n(2A))/u_n(A)->0`, as `A->infinity`
with `T>=4A`. This kills any fixed positive `c` and finite `C`
in the pointwise inequality
`s_n(A)+C(u_n(A)-u_n(2A)) >= c u_n(A)`
**despite `A>z(n)=2`**.

Even allowing nonnegative shell errors with a **uniform**
`sum_A epsilon_n(A)=O(1)` does not restore the restricted lemma:
sum over dyadic `A=2^j` from a fixed threshold to `T/4`.
All selected mass through T is at most
`sum_{k>=0}3^(-k)=3/2`, and the potential drops telescope to <=1.
But Mertens gives
`sum_{A} u_n(A) >= c0 sum_{j<=log_2(T/4)} 1/j`,
diverging like `c0 log log T`. A fixed bounded total error cannot pay
this increasing shortfall. This is an asymptotic obstruction to the
**unproved bridge in #233**, not to Erdős #460.

### What survives?

The constructed blocked prefix reaches only `T=O(log n(T))`.
It does **not** make the entire weighted greedy sum bounded.
A future shell inequality must either start *beyond the effective
near-primorial cover height*, not merely `z(n)`, or include a budget
that measures large coverage by all anchored primes except a few.
In terms of the logarithm of the endpoint, the bad region is much
smaller than the scales needed for full pointwise divergence.

## Reproducible finite witness

At `A=16`, `T=64`:

`n=78192254239604647322180`, actual strict selected prefix
`[1,3,9,27]`; `z(n)=2`;
`s(16)=1/27`, `u(16)≈0.22927823`,
`u(16)-u(32)≈0.03189720`.
Thus the exact rational comparison

`s(16)+2*(u(16)-u(32)) < u(16)/2`

holds. All inequalities are checked with Python `Fraction`, not
floating-point thresholds.

The checker runs the literal sequential gcd rule through T; independently
confirms every rejected offset is anchor-blocked, every selected translate
is T-rough, the claimed-prime potential, and positive/negative boundary
controls at T=32,64,128,256,512,1024.

```bash
python3 research/prime-hole-shell/check.py
python3 -O research/prime-hole-shell/check.py
lake build Finite
lake env lean -DwarningAsError=true research/prime-hole-shell/PrimeHoleShell.lean
```

## Precise status and next attack

- **PURE:** exact finite classification, to be Lean-certified by CI.
- **COMPUTATIONAL:** six exact-gcd history windows and an exact rational
  falsifier, normal and optimized Python.
- **WRITTEN / classical:** asymptotic divergence of unpaid restricted
  potential, from Mertens and summation.
- **OPEN:** a scale-corrected (post-coverage) shell inequality, or another
  method proving all-endpoint `S(n)->infinity` or producing actual
  bounded full sums on an unbounded sequence.

Do not describe a PR build as certified until the exact commit and
its CI are verified. Do not merge draft into main or assert priority.
