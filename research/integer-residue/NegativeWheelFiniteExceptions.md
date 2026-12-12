# Negative residues with arbitrary fixed prime exceptions

## Exact target and current evidence

For fixed positive integers r and M, and every real C, there exists D such that
every n > D satisfying

    q prime, q <= D, q does not divide M  ==>  q divides n+r

has full strict anchored greedy reciprocal cost W(n) > C.

The residues at the prime factors of M are arbitrary. The statement is
uniform at every endpoint with these congruences, and uses all selected
offsets 0 < a < n. It assumes no bounded-cost hypothesis, no endpoint
average, and none of PR170's written sieve estimates.

**Status at this commit:** complete written proof, Lean implementation awaiting
an exact-source successful build. The source and configured workflows do not
by themselves certify a theorem. The dedicated divergence workflow compiles
the actual ledger, all arithmetic dependencies, the existing prime reciprocal
supply transport, and the six new target declarations. Only standard Lean
axioms are permitted. No full #460 resolution or historical priority claim.

## Uniform finite inequality

Let P be any finite set of primes p satisfying

    max(r,M) < p,  M*p <= D.

Under the same hypotheses, the actual canonical owners e_p obey

    0 < e_p < n,  e_p + r = k_p*p,  1 <= k_p <= M,
    e_p <= M*p-r.

They are pairwise distinct. Consequently

    sum_{p in P} 1/p <= M * W(n),

and therefore W(n) >= (1/M) sum_{p in P} 1/p.

### 1. Coprime wheel

First suppose gcd(n+r,M)=1. For each eligible p take d=M*p-r.
The cutoff M*p<=D includes p itself even when M=1 and d<p.
The agreement implies p divides n+r, and hence n-d.

Every earlier conflicting prime q divides a positive offset gap, so q<=d.
If q divides M, then q dividing n-d forces q dividing n+r, contradicting
coprimality. Otherwise agreement gives q dividing n+r. Subtraction gives
q dividing M*p, whence q=p.

Thus d is selected, or a strictly earlier selected offset owns p.
The canonical owner e_p is at most d. Since p divides both n+r and n-e_p,
it divides e_p+r. As p>r>0, the owner is positive; writing e_p+r=k_p*p
gives 1<=k_p<=M.

If e_p=e_q, then k_p*p=k_q*q. For distinct p,q>M, primality forces
p dividing k_q, which is impossible because 1<=k_q<=M<p.
This proves distinct actual owners, not merely distinct prime labels.

### 2. Arbitrary exceptional residues

Starting from M, repeatedly remove a common prime factor of n+r and the
current multiplier. This terminates at a positive divisor K of M with

    gcd(n+r,K)=1,

while retaining every prime factor of M that does not divide n+r.
Thus every prime q<=D outside K divides n+r: either it already does, or,
if it did not, it could not have belonged to M.

The coprime-wheel argument applies at this same endpoint with K<=M.
Each owner has multiplier at most K, hence at most M. This normalization
also works for repeated prime factors. No factorization oracle or
squarefree assumption is used.

### 3. Prime harmonic mass

For any C, choose a finite set P of primes exceeding max(r,M) with

    sum_{p in P} 1/p > M*C.

Such P exists by the classical divergence of prime reciprocals, imported
from Mathlib through IntegerResidue.prime_tail_supply. Set D=M*max(P).
The finite inequality forces W(n)>C at every permitted n>D.

The theorem also transports to the repository's translated-mark predicate
and weight through the already explicit translated_weight_eq bridge.

## Fixed finite exceptional sets and sequences

For any fixed finite set E of primes take M=product(E), with empty product 1.
The congruence condition is then agreement with -r modulo all small primes
outside E.

In particular, if n_i tends to infinity and, for every prime q outside E,
n_i is eventually congruent to -r modulo q, then W(n_i) tends to infinity.
For each finite cutoff there are only finitely many required congruences,
so their individual eventual thresholds have one common maximum.
The fixed parameters r>0 and E are essential to this statement. An
exceptional set growing freely with i is not covered.

## Controls and independent evidence

The core Python checker was independently run in normal mode before the
workspace interruption: 8,958 scans, 8,412 prime owners, 534 restricted
families, 4,486 unit-wheel checks, 907 nonempty lower bounds, 7,085 sharp
owners and six controls. Optimized-mode and fresh build evidence must come
from the actual run receipt.

A separate BigInt implementation in the parent session checked 534
constructed anchored prefixes, 4,948 source primes and 70,156 distinct-prime
owner pairs; 2,332 source primes used M>1 and 4,014 attained e_p=M*p-r.
Parameters: M in {1,2,3,5,6,10,30}; r in {1,2,3,7,11};
D in {10,20,40,80,160,300}; t in {1,2,3,5}, gcd(t,M)=1;
Q=product of primes q<=D not dividing M; n=Q*t-r>D.
The scan compared literal gcds with every earlier selected mark.

Sharp example: n=104,r=1,M=2,D=10 gives p=3 an owner e=5
and p=5 an owner e=9.

The normalization independently passed 16,448 finite (N,M) divisor tests,
including N=0, and 831 weak-agreement inputs, with 5,904 source owners.
Example n=209,r=1,M=2,D=10 reduces to K=1 and p=3 has owner e=2.

These are finite arithmetic controls; they do not replace kernel checking.
Removing r>0 breaks positive-owner transport: n=6,r=0,M=1,D=3,p=2
has owner zero. Removing agreement breaks it at n=4,r=1,M=1,D=3,p=2.

## Exact remaining wall

This excludes a complete structured family of potential bounded-cost
endpoints. It does not control the residual global weighted owner cuts in
PR170 at arbitrary endpoints. The same-endpoint general o(log n) cut
estimate is still open. No density-one theorem is substituted for it.

## Sources and attribution

- Existing integer-residue work: parent commit
  9cc0f3fa8e1ccd207ad443c5b6f42fa033b33072.
- Prime harmonic divergence: Mathlib NumberTheory/SumPrimeReciprocals.lean
  at 0df444a360eaa60ab8c11dca51a86af692955474, with its Apache 2.0 notices.
- Core actual process: research/AcquisitionFixedPoint.lean in this repository.
- The original question: https://www.erdosproblems.com/460

The arithmetic extension is independently written. Existing prime
reciprocal divergence and earlier exact-coordinate bridges are attributed
donors. The bounded public duplicate search did not locate this precise
fixed-exception statement; that search is not a priority certificate.
