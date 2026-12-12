# Fixed-hole wheels defeat the restricted shell-potential flip

**Result:** unconditional finite Lean theorem plus written unconditional
falsification of the specific restricted shell lemma proposed in PR #233.
This is not a disproof or proof of pointwise Erdős #460.

Parent: PR #243 at `6d9cf79cee7c92fc47872cd2009535e2b0279580`.
The actual greedy model is unchanged: offset 0 is selected, then scan all
positive offsets strictly below n. No fake blocker graph is used.

## Exact finite structural theorem

Let q be prime, D<n, q not divide n, and every prime p≤D other than q
divide n. Then for every positive a≤D,

`selected n a ↔ ∃ k : Nat, a = q^k`.

Proof: every prime divisor p of an accepted a must equal q; otherwise
p divides n and n-a, contradicting coprimality with offset zero.
Conversely suppose all prime divisors of a equal q. Any common prime p
of n-a and an earlier mark n-b divides a-b, hence p≤a≤D.
If p differs from q, it divides n, thus a, contradiction. If p=q,
then a>1 (since p≤a-b), so q divides a, hence n, also a contradiction.
Strong induction identifies positive q-pure integers with powers of q.

For any D,M and prime q choose F to be the product of the positive
integers at most D not divisible by q. Then
`n=F*(q*(D+M+1)+1)` is a genuine endpoint above D and M and has the
required wheel. This avoids an existence assumption on CRT residues.

For q≥3, any two distinct increasing prefix rows a<b satisfy 3a≤b.
In Lean, for every integer K, the exact finite list of actual prefix
rows has scaled mass `sum (K/a)` (natural-number division), and

`2 * scaledMass K (prefixRows n D) ≤ 3*K`.

The bound even holds for rounded integer weights; choosing K as the
product of the nonempty positive row inventory makes all divisions
exact. Dividing by K gives the written rational adapter
`sum_{a≤D, selected} 1/a ≤ 3/2`. The same result follows directly
from the geometric series. No bound on offsets beyond D is claimed.

## Falsification of PR #233 including summable errors

PR #233 defines z(n) as the largest initial wheel cutoff (all primes
through z divide n), dyadic shells A=2^k, shell mass
s(A)=sum_{A<a≤2A, selected}1/a, and u(A) as the product of
(1−1/p) over primes p≤2A claimed by offset ≤2A or dividing n.

Its proposed restricted flip asserts constants c>0, C and a
uniformly summable error budget such that for A>z(n), 2A<n,

    s(A)+C*(u(A)-u(2A)) ≥ c*u(A)-epsilon(A),
    sum_A epsilon(A)=O(1).

Interpret the error as nonnegative or as having uniformly bounded
partial sums, as is required for the proposed telescoping argument.

**This is false even with the summable error.** Fix q=3, D≥8.
The Lean construction has 2|n, 3∤n, so z(n)=2 exactly.
For all k=2,...,m where 2^(m+1)≤D, the shells are admissible and disjoint.
Their total selected mass is at most 3/2. The potential is nonincreasing:
the set of claimed primes within its cutoff is nested as A grows.
Since 0<u≤1, all drops telescope to at most 1. Thus the summed LHS
is at most 3/2+max(C,0), independently of D or n.

For every A, the set of primes used in u(A) is a subset of the primes
≤2A, so u(A)≥product_{p≤2A}(1−1/p).
Classical Mertens' product theorem gives an absolute c0>0 and k0
with this lower bound at least c0/k for A=2^k, k≥k0.
Therefore the summed RHS is at least

    c*c0*sum_{k=max(2,k0)}^m 1/k - E,

where E is the uniform partial-sum bound on the errors. It diverges
as m→∞, a contradiction. The endpoint is chosen afresh for each
D=2^(m+1), and all sums for that D are at that same endpoint.
No average, density assertion, or fixed initial-prime cutoff is used.

This also rules out any correction that charges only a bounded
one-time wheel potential plus uniformly bounded errors on all
scales A>z(n). The bound z(n) does not measure the extent of the
anchor obstruction when the wheel has holes. For this family an
appropriate anchor-coverage cutoff must also see primes much larger
than the first hole, or the argument must explicitly discard and
budget these initial scales. It does NOT refute a shell estimate
restricted to A≥n^delta, or to A sufficiently above log n.

## Verification and limits

`OneHoleWheel.lean` is core-only Lean 4.36.0, imported through
`PrimorialPrefix` and the pinned `AcquisitionFixedPoint`.
Thirteen named declarations are audited, warnings fatal, no admissions.
The finite arithmetic and exact scaled-mass bound are kernel checked.
The real/rational common-denominator adapter, classical Mertens
theorem and infinite harmonic divergence above are written, not
formally checked here. The separate replay is independent of Lean
and computes exact rational shell ledgers, not asymptotic evidence.

Related prior repository work: PR #169 gives a completely filled
wheel prefix, #141 treats a three-owner obstruction, #231 kills an
unrestricted flip, and #233 proposes the restricted shell flip.
PR #160's one-hole *modified scan* is a different mechanism; here
the scan itself is genuine and only a prime is omitted from n.
No historical priority claim.

Reproduce: `bash research/check-one-hole-wheel.sh`. Scoped core build,
not root Lake build. Draft only; no external submission, merge,
or claim of full Erdős #460 resolution.
