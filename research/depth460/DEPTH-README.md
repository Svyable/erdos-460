# Factor-depth and first-residue descent cuts for #460

For p the least prime not dividing n, every rough offset a>0 has no prime
factor below p. The same is true of every positive anchored greedy-selected
offset strictly below n. Therefore any prime factorization of such an offset
satisfies a >= p^k for k factors (multiplicity counted), and a<p^k implies
fewer than k factors. In particular the prime-only window is a<p² (except
1), sharpening the earlier a<2p result. Dirichlet supplies a sharp boundary
for every prime p: choose a prime ell>p² with ell ≡ -p² modulo the product
of primes smaller than p, then n=p²+ell. The least missing prime is p and
a=p² is rough. This Dirichlet general sharpness is written; the included
exact finite checks witness p=2,3,5,7,11,13.

For fixed k and p tending to infinity, even the **full anchored mass**
through p^k is at most the Euler product over primes in [p,p^k], hence
k+o(1) by Mertens. The injective prime-factorization/weight argument is
written, not a Lean endpoint. This bounds each fixed-depth prefix but
does not give an upper bound on the full sum.

For prime p with first residue r=n mod p>0, if r fails at its scan
deadline, an earlier accepted b<r owns a blocking prime q dividing both
n-r and r-b. Thus q<p and 2(n mod q)<r. The literal finite scan, with the
unconditional insertion of 1 and optional zero anchor, supplies this
edge; every repeated first-attempt chain terminates at an accepted first
residue or zero. Positive-root chains have 2^k * last_residue <= first;
for any nonempty chain, including zero roots, 2^(k-1) <= first. Thus depth
is logarithmic even when zero is permitted. Actual negative control:
n=62, p=17 first attempts 11, q=3 is owned by 5; its first residue 2 is
rejected by anchor 0. No positive-root charging theorem follows.

The module proves the divisor-definition of primality and factor-list
existence in Lean core, and supplies the explicit list scan. This is a
standalone mathematical model of the FC scan; a formal equality adapter to
the existing Mathlib Finset definitions is not included. The 17 audited
declarations are kernel checked in Lean 4.36.0. The missing obligation is
uniform mass/fan-in control across growing factor-depth layers and roots,
not termination. Parts (i) and (iii) remain open.

Use `lean -DwarningAsError=true -o Depth460.olean Depth460.lean`,
`LEAN_PATH=. leanchecker -v Depth460`, and `python3 -O check_depth.py`.
No novelty or full conjecture claim.
