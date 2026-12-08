# Density-one divergence of the rough and full truncated sums

2026-12-06. Written proof candidate, not Lean-checked or independently refereed. Builds on the forced-rough lemma and finite residue description in PR #3. No priority claim. This is a density-one statement, NOT the pointwise Erdős 460 conjecture.

## Theorem

For both greedy conventions, let R(n) be the sum of 1/d over positive offsets d<n for which n-d has no prime divisor <=d. All these offsets are forced by greediness (including in the zero-initial convention). Let S_b(n) be the full positive-offset truncated sum. Then, for every fixed real T,

    lim_(N->infty) (1/N) #{1<=n<=N : R(n)<=T} = 0.

Since S_b(n)>=R(n), the full truncated sum also tends to infinity in natural density for both conventions. This does not rule out a sparse infinite exceptional sequence. In particular it cannot be promoted to a solution of the original pointwise problem.

## 1. A profinite random sieve

Take independent uniform residues X_p mod p for every prime p, with the product probability measure (equivalently the projection of Haar measure on the profinite integers). Define

    I_d(X) = 1 iff X_p != d mod p for every prime p<=d;
    R_D(X) = sum_(1<=d<=D) I_d(X)/d;
    R_infty = lim_D R_D, allowed to be infinite.

The event I_1=1 is certain. For fixed D, this prefix depends only on residues modulo Q_D=product_(p<=D) p. By CRT it has exactly the same law as the limiting empirical prefix for integer n>D. The condition includes the translate 1, which has no prime divisors.

Write a_d=E I_d=product_(p<=d)(1-1/p) and w_d=a_d/d. Both a_d and w_d are nonincreasing. Put A_D=sum_(d<=D) w_d.

## 2. Divergence of the first moment, with an elementary lower prime-product bound

The classical lower Mertens product bound a_d >= c/log d for d>=2 suffices. Here is an elementary proof of the needed direction, avoiding any asymptotic prime-number theorem.

From the binomial-coefficient argument in ProperLimitingLaw.md, the reciprocal sum of primes in [2^i,2^(i+1)) is at most 2/i for i>=2; handle the initial block separately. Consequently sum_(p<=x) (log p)/p <= C log x for x>=2, for an absolute C, since each dyadic block contributes at most 3 log 2. Set s=1+1/log x. For each prime p<=x,

    log((1-p^(-s))/(1-p^(-1)))
      <= (p^(-1)-p^(-s))/(1-p^(-1))
      <= 2(s-1)(log p)/p.

The last inequality uses 1-exp(-u)<=u. Multiplying the ratios, and using the finite Euler product at s>1,

    product_(p<=x) (1-1/p)^(-1)
      <= exp(2C) product_(p<=x) (1-p^(-s))^(-1)
      <= exp(2C) sum_(m>=1) m^(-s)
      <= exp(2C)(1+log x).

The finite product expands into the sum over integers supported on those primes. The final inequality is the integral comparison. Thus a_d >= c/log d after adjusting c. The elementary divergent series sum 1/(d log d) shows A_D -> infinity.

## 3. Uniform weighted second-moment bound

For d<e, independence across primes gives

    E(I_d I_e)/(a_d a_e)
      <= F(e-d) := product_(p | e-d) (1+1/(p-1)).

Indeed a prime p<=d contributes p/(p-1) if it divides e-d and (1-2/p)/(1-1/p)^2<=1 otherwise. The primes d<p<=e affect only I_e and cancel. This includes p=2, where the unequal-residue numerator is zero.

Expand the finite divisor product as

    F(t)=sum_(a|t, a squarefree) c(a),
    c(a)=product_(p|a) 1/(p-1), c(1)=1.

For any positive a and any d, monotonicity of w gives

    sum_(j>=1, d+ja<=D) w_(d+ja)
       <= (1/a) sum_(e=d+1)^D w_e.

Partition the tail into complete blocks of a consecutive indices, plus a possible incomplete block; the last weight of each complete block is at most the block average. Multiply by w_d and sum in d. Thus

    sum_(d<e<=D, a|e-d) w_d w_e
       <= (1/a) sum_(d<e<=D) w_d w_e.

All divisor sums are finite (a<=D), and

    sum_(a<=D, a squarefree) c(a)/a
      <= product_(p<=D) (1+1/(p(p-1)))
      <= exp(sum_(m>=2) 1/(m(m-1))) = e.

Consequently

    E R_D^2
      = sum_(d<=D) a_d/d^2 + 2 sum_(d<e<=D) E(I_d I_e)/(de)
      <= 2 + e A_D^2.

The first sum is at most 1+integral_1^infty t^(-2) dt=2. By Cauchy-Schwarz on the event R_D>A_D/2 (equivalently Paley-Zygmund),

    Pr(R_D>A_D/2) >= A_D^2/(4(2+e A_D^2)).

As A_D -> infinity this has positive liminf. For every fixed T, choose arbitrarily large D with A_D/2>T. Monotonicity gives Pr(R_infty>T)>=1/(4e) by taking a supremum over D. Continuity from above as T->infty yields Pr(R_infty=infty)>=1/(4e)>0.

This weighted pair estimate is the same elementary divisor expansion as NoAtomAtZero.md, but adapted to unequal sieve cutoffs and nonconstant monotone weights.

## 4. Upgrade positive probability to probability one by translation

Let U be translation by 1 simultaneously in every residue coordinate. It preserves the product measure. For each d>=1,

    I_(d+1)(UX) <= I_d(X).

If d+1 is not prime, equality holds. If d+1=p is prime, the only possible loss is when X_p=d mod p. Therefore

    E sum_(d>=1) (I_d(X)-I_(d+1)(UX))/(d+1)
       <= sum_(p prime) 1/p^2 <= 2.

Tonelli implies the nonnegative loss sum is finite almost surely. The change of harmonic weights from 1/d to 1/(d+1) also costs at most sum_(d>=1) 1/(d(d+1))=1, deterministically. Since I_1(UX)=1, the two sums R_infty(X) and R_infty(UX) either both diverge or both converge, outside a null set. No subtraction of infinities is needed: compare finite partial sums using the bounded total loss and the weight difference.

The translation U is ergodic on the product of prime residue spaces. For completeness, if an event B is invariant modulo null sets, its intersection measure with each residue class modulo a fixed finite squarefree Q is equal across the Q classes, since U acts transitively on them by CRT. Hence B is independent of every finite cylinder. The cylinders generate the product sigma algebra; by the monotone class theorem B is independent of itself. Thus Pr(B) is 0 or 1.

Apply this to B={R_infty=infty}. Section 3 shows positive probability, so Pr(B)=1. In particular for each finite T, Pr(R_D<=T) decreases to zero.

## 5. Transfer to integer inputs

For n>D, the first D terms of R(n) agree with R_D on the residues of n. Nonnegativity implies R(n)>=R_D(n). For each D, eventual periodicity and CRT give

    limsup_(N->infty) (1/N) #{n<=N : R(n)<=T}
       <= Pr(R_D<=T).

First take N->infty, then D->infty. The right side tends to zero, proving the theorem. No claim about the rate of this convergence or a uniform-in-n lower bound is made.

## Scope relative to Li (arXiv:2606.17955v2)

Eric Li settled the average order, the almost-all-n statement, and the (2+ε) pointwise upper bound for the shifted pairwise-coprime extremal problem (Erdős 1210), and named two obstructions blocking a full variance/divergence result: (i) the shifted-prime second moment for d > √(2N); (ii) finite-u rough correlations. This note removes NEITHER obstruction:

- (i) is sidestepped, not removed: the second-moment bound in §3 is computed in the profinite random model, where residues at distinct primes are independent by construction. The deterministic shifted-prime correlations that block the uniform case never arise in that model, and the §5 transfer only recovers a density statement.
- (ii) is likewise sidestepped: the transfer gives divergence in natural density only, which is compatible with a sparse infinite exceptional sequence on which finite-u rough correlations keep the sum small. No uniform or pointwise lower bound is claimed.

So this note is a density-one result that lives strictly below Li's obstructions; it does not attack them. Any future claim of pointwise/uniform truncated divergence must name which obstruction it removes, with proof.

## Verification and scope

The original source and discussion are https://www.erdosproblems.com/460 and https://www.erdosproblems.com/forum/thread/460 . Relevant prior art: the random residue sieve of Banks, Ford and Tao, https://arxiv.org/abs/1908.08613 ; the forced-rough reduction and prior arithmetic results are attributed in ElementaryProper.md. This note has not established novelty. The elementary first moment, weighted divisor counting, Paley-Zygmund argument, translation-invariance estimate, CRT ergodicity, and periodic transfer are separate formalization targets. No custom axioms, registry claim, or assertion of pointwise divergence. The existing finite sieve-counting library can be reused for the one- and two-offset expectations, but no new Lean declaration is claimed here.
