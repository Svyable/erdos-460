# Translated owner profiles: a finite extension of #460's determinant restriction

## Status and scope

This branch extends PR #184 at commit `90310ba5d7c5933b4a55b19ce65422b48b4917cb`. The parent treats common profiles whose slot indices agree. Here the two profiles may differ by a fixed translation. The arithmetic theorem also separates coprimality from primality; the actual acquisition-ledger corollary restores the prime and owner hypotheses.

This is finite arithmetic toward the weighted owner-overlap problem. It does not bound total owner excess, prove divergence, construct a bounded-cost subsequence, or certify the analytic supply in PR #170. The determinant method itself is elementary; no general-method novelty or full-result priority is claimed.

## 1. Derive the obstruction from the endpoint

Fix an endpoint n, a selected owner b<n, and target primes p<r with b<tau(p). Put

```
M = n-b
a = floor(n/p), c = floor(n/r)
u = n mod p, v = n mod r
G = a-c
```

If a prime q is owned at b, then q divides M. If it also blocks a p-slot i and an r-slot j, it divides a-i and c-j. Therefore it divides G-h, where h=i-j. Distinct such q's combine into a squarefree product Q dividing both M and G-h. All labels must refer to the same actual owner and endpoint.

The exact signed identity is

```
pr(G-h) = (r-p)M + D_h
D_h = b(r-p) + pv - ru - prh.
```

Consequently Q divides D_h. It cannot be zero. If it were zero, reduction modulo p would give p | rM. Coprimality of p and r then gives p | M, contrary to the target still being unacquired at the selected owner b.

Since 0<=u<p and 0<=v<r, we have |pv-ru|<pr. Hence the written sharper inequality is

```
Q <= |D_h| < pr + |b(r-p)-prh|
             <= pr(1+|h|) + b(r-p).
```

The Lean declarations use natural-number translations s,t, with the p-profile at slot k+s and the r-profile at slot k+t. The finite bound is

```
Q < pr(max(s,t)+1) + b(r-p).
```

Both orders of the shifted quotients are treated explicitly, so natural subtraction cannot silently turn a negative difference into zero. Normalize min(s,t)=0 by moving their common part into k; then max(s,t)=|h| and the displayed natural-number envelope is the signed bound above. The centered absolute-value refinement is written and tested; it is not promoted to a Lean theorem unless a named declaration states it.

The arithmetic layer only needs positive coprime p<r and p not dividing M. The ledger layer obtains this last condition from actual selected ownership and target lateness. No prescribed distribution of owners enters the finite result.

## 2. What the translation adds

The parent theorem applies when the same blocker label occupies equal slot indices for the two targets. That condition is restrictive: a label may recur on both targets with all indices displaced by one or more positions.

For example, at the actual anchored greedy endpoint n=287:

```
owner b=1: n-b=286=2*11*13
targets p=17, r=19
q=11: slots (5,4)
q=13: slots (3,2)
```

The two labels have the same translation h=1. Their product is Q=143, the determinant is -572, the centered envelope is 644, and the formal natural envelope is 648. The shifted quotient difference is zero in this example; the owner modulus remains controlled because the determinant is nonzero. This tests a boundary that a proof requiring a strictly positive quotient difference would miss.

This extension compares translated common profiles while retaining the actual acquisition ledger. It does not turn different prime labels into different owners.

## 3. Falsifiers and perturbations

### Mixing translations

At the same endpoint n=287 and owner b=1, take targets p=5 and r=17. Label 11 has translation -3, while label 13 has translation 2. Their product 143 exceeds the parent's equal-slot envelope

```
5*17 + 1*(17-5) = 97.
```

Thus the complete shared label set cannot be inserted into a theorem for one translation. Partitioning by translation is valid. With slots in [0,J), there are at most 2J-1 classes, and each class has its own determinant bound. Multiplying those bounds often loses too much to improve the elementary cardinality bound. This is a remaining obstacle, not an aggregate estimate.

### Removing lateness

For n=43, b=1, p=2, r=3 and h=0,

```
gcd(42, floor(43/2)-floor(43/3)) = 7 = 2*3+1*(3-2).
```

Strictness fails. The target 2 is already owned at b, so the required hypothesis really is absent.

### Removing coprimality

For n=1516, b=1, p=6, r=10 and h=0, p does not divide M=1515, but gcd(p,r)=2. The determinant vanishes and

```
gcd(1515,252-151) = 101 > 6*10+1*(10-6) = 64.
```

This rules out weakening the coprime hypothesis to mere distinctness of arbitrary strides.

### Moving the endpoint

The ticket consisting of owner 1 and labels 11,13 at n=287 cannot be copied to n=288: 143 does not divide 288-1, and the actual owner map changes. The replay checks this explicit perturbation as well as rebuilding every tested history independently.

## 4. Computational replay

The checker compares a direct greedy gcd scan against a separate prime-acquisition scan. It rebuilds full strict histories at all endpoints 2 through 800, then forms common legal profile labels at actual positive owners for primes p<r<=43 and slot window J=7.

Both ordinary and optimized Python passed:

| Check | Count |
|---|---:|
| Full endpoints | 799 |
| Common profiles with a fixed translation | 7,783 |
| Profiles with nonzero translation | 6,888 |
| Profiles containing at least two labels | 18 |
| Target/owner combinations with several translations | 12 |
| Additional exact arithmetic cases | 335,447 |
| Arithmetic cases containing a composite coprime stride | 260,771 |

An independent JavaScript replay agreed on all five actual-profile counts before the Python checker was written. These are regression controls for exact finite statements. They provide no asymptotic evidence about the full reciprocal cost or the high-block demand of PR #170.

## 5. Certification and the next mathematical gap

The dedicated replay script pins Lean 4.36.0, compiles the actual parent dependency closure and the new module with warnings fatal, rejects proof escapes, audits every named transitive axiom report against propext/Classical.choice/Quot.sound, and runs a separate leanchecker process. It then runs the exact checker in both Python modes. The PR body records the checked commit and whether remote CI has completed; a parent's success is not a receipt for this branch.

The remaining task is to control the sum of repeated row weights across different translations, target primes, and shared owners on the SAME endpoints with bounded FULL strict cost. A large family of actual common profiles must force either sufficient distinct owner cost or a quantitative obstruction that survives summing over the translation classes. No such weighted implication is proved here.

Pyramid -> Bridge -> Clone record:

- Crossed: actual ownership implies divisibility of n-b; common translated incidences imply a common shifted quotient divisor; selected-owner lateness prevents determinant zero; distinct prime labels combine into one product.
- Crossed by finite arithmetic only: that product obeys the translated-profile envelope.
- Still open: a sufficiently strong aggregate overlap estimate; the analytic row-supply formalization; the bounded-full-cost endpoint contradiction.
