# First-odd residue cut and same-endpoint joint lower/deep budget

Original proof parent #130 exact commit 6b9e4017ee6398d36a6d31bfee0dfadec1b53f3d;
replayed on updated #130 head 9101fcc6feb4736acd4fe271f14df408c9717c7f;
#122 exact 5b675c136e17baf956dd2b83e941c60b3bca85b7;
#111 exact 4f3bfa490424ed1583428e233284e1d6a54e70de.
The analytic comparison in #95 (6d2092fe852ffd33aee3d72bb7a6f36e20c86c02)
is not imported or assumed. Its eventual arithmetic error bound remains
a separate analytic premise. This is NOT a resolution of #460.

## Statement and hypotheses

Greedy true n B iff B(a) is equivalent to 0<a<n and coprimality
of n-a with every earlier active n-b, including b=0. The lower
quarter-rough reduction uses even n, a>=8, a<n, every prime divisor
of n-a greater than a/4, all prime divisors of n <=Y, and a>3Y.
The two reserve obstructions then vanish. Every actual rejection
has a selected positive owner b with a=b+2p and 2b<a.

The new constraint is not just congruence: b<2p, b is odd (n even,
anchor tested), and p is odd. Thus b is the FIRST odd representative
of n mod p, uniquely given by r=n%p if r is odd, otherwise r+p.
Define t(n,p)=b(n,p)+2p. The exact arithmetic pool P(n,L,U) consists
of primes p in range U+1 with the OwnerTarget conditions, anchor
coprimality, L<=t<=U and 2b<t. An arithmetic row is live iff B(b).
For every quarter candidate in scope, rejected iff it lies in the
image of the live pool. Every candidate outside the entire arithmetic
image is forced, without running the scan. Multiple prime witnesses
at one target are deduplicated in the image.

For each owner b, all distinct billed primes have product dividing
n-b. If each p>=Q>1 and n<=Q^K, its fibre has cardinality <K.
When 3|n, b is anchor-coprime, and targets >=12, #122 adds spacing
12. Combining these:
  cap = min(floor((U-L)/12)+1,K-1),
  sum_{p in fibre} 1/(b+2p) <= cap/max(L,2b).
For L>=12 choose Q=floor(L/4)+1, automatic from quarter roughness.
Partition the live prime pool by its actual selected owner, once
per owner. The sum of these fibre tariffs dominates the exact
reciprocal weight of the omitted lower candidates. All divisions
are rational, explicitly coerced; no integer truncation.

For any anchor convention, deep d with 0<d<n and every prime factor
p of n-d > F*d for F>=1 is forced. Let D be deep offsets satisfying
U<d and d^2<n, A quarter candidates in [L,U]. At the SAME n:
  W(selected A) + W(D) <= W(full strict greedy).
  W(A minus arithmetic image) + W(D) <= W(full strict greedy).
  W(A) + W(D) <= W(full strict greedy) + live owner tariff.
The second and third conclusions use the anchored lower hypotheses
above; the third additionally uses 3|n, L>=12 and n<=(L/4+1)^K.
An elementary same-index order wrapper transfers divergence of a
pointwise joint lower bound, and negation is exactly a cofinal
joint bounded subsequence. No independence of the two terms is used.

## Hypothesis ledger

- Crossed: exact chronological anchored Greedy; quarter predecessor
  iff under the displayed prime-cap and reserve hypotheses; first
  odd representative (proved, not an arbitrary CRT assignment).
- Crossed: distinct witnesses, integer factor product, 3-wheel
  spacing, disjoint upper/lower domains, direct forced deep condition.
- Not crossed: #95 analytic error estimate; any uniform estimate of
  the arithmetic image complement; any small relative live tariff
  bound, general endpoint prime-cap coverage, or CRT height control.
- For exact primorials choose Y as the largest prime factor. The
  theorem also applies to even endpoints with the same cap condition,
  but this does not establish a divergence statement for all n.

## Exact missing lemma / next flip

For n=P(Y), take lower A in 3Y<a<L95(n) and D in
L95(n)<=d, d^2<n, all factors > floor(log n)*d. Prove the
joint cut mass W(A minus arithmetic image)+W(D) tends to infinity,
or prove a sufficiently strong lower bound on W(A)+W(D)-live tariff.
Either would rule out a bounded subsequence **within exact primorials**.
A bounded cut alone is not a bounded full cost. A full negative
resolution needs an actual unbounded n_i with bounded full sums
(or the conditional #95 equivalence and its independently verified
analytic error plus a cofinal joint bounded core, within scope).
No separate low/deep minima can be combined.

The written and Lean-weighted #129 shifted odd-wheel falsifier
(c557678ff7bf3d78bea07777534cbdf198300747) already rules out a
uniform per-owner quarter-rough reciprocal tariff for unrestricted
endpoints. The height parameter here cannot be deleted.

## Reproduction

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
fresh isolated module replay with warningAsError. Exact-head
workflow residue-cut.yml checks all 20 named new axiom reports,
only propext/Classical.choice/Quot.sound, and zero admissions.

Independent Python: python3 research/owner-wheel/residue_cut_replay.py
and python3 -O research/owner-wheel/residue_cut_replay.py. The checker
enumerates first odd residues independently, scans actual gcd/factor
events, checks integer products, spacing, rational tariffs, same-n
joint sums, and strict threshold controls. The 582 small windows
contain 1230 candidates, 66 rejected, 1161 cut marks, 579 strict
improvements over the raw prime-band cardinality. The exact
19-primorial owner 31 rejects 89 and 149; multiple reuse is preserved.
Sampled minima through the 23-primorial are diagnostics, not an
asymptotic theorem. No full resolution, novelty priority, upstream
action, registry action, or merge.
