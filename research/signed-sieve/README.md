# Signed finite sieve and integer witness certificates

This is a finite proof package for the Erdős #460 research program, with a separate arithmetic exchange donor for the extremal lane. It does not resolve #460 or claim mathematical priority.

Recorded local verification: Prefix.lean compiled with exit 0 and all six target audits using only propext/Classical.choice/Quot.sound. The three other modules remain pending a completed final compile; they are proof candidates. All independent arithmetic regressions passed. verification.json records exact source hashes and the observed CI queue state. The pull request remains draft until its full gates succeed.

## Start with the shape

A row of pair correlations has positive and negative entries. The cumulative signed row is exactly a negative sum of modular remainders. A decreasing nonnegative weight cannot reverse that sign. The variance then has no positive total off-diagonal contribution.

An integer witness count cannot sit strictly between consecutive integers k and k+1. The quadratic (W-k)(W-k-1) is therefore nonnegative at every outcome. Each zero witness contributes exactly k(k+1). If the total quadratic defect is less than that amount, there are no zero outcomes anywhere in the finite inventory.

These are two different bridges. The first controls an averaged second moment; the second can turn sufficiently precise complete moments into a pointwise finite certificate.

## Exact formal specifications

### 1. Signed divisor prefixes

For a finite list of positive integer moduli q and nonnegative rational coefficients c, define

    K(h) = sum c * 1_(q divides h),
    mass = sum c/q,
    D(H) = sum c*(H mod q)/q.

Prefix.lean proves, for every H,

    sum_(h=1..H) K(h) = H*mass - D(H).

Under the explicit normalization mass=1,

    sum_(h=1..H) (K(h)-1) = -D(H) <= 0.

It then proves the same nonpositive sign after multiplication by a nonnegative nonincreasing finite sequence, via an exact summation-by-parts identity. Empty rows and modulus one are included.

The nonnegative coefficients and normalization are explicit hypotheses. No assertion about arbitrary overlapping moduli is hidden in the definitions.

### 2. Literal finite variance, with the pair-law bridge visible

Variance.lean defines a finite rational probability law, expectation, centered-square variance, and covariance as actual finite sums.

Its main composition theorem assumes:
- indicator variables X_i and nonnegative weights w_i;
- a valid, normalized divisor expansion for each covariance row;
- the exact pair identity

      Cov(X_i,X_j) = E[X_i]*E[X_j]*(K_i(j-i)-1),  i<j;

- nonincreasing effective weights w_i*E[X_i].

It concludes

    Var(sum_i w_i X_i) <= sum_i w_i^2 Var(X_i)
                        = sum_i w_i^2 mu_i(1-mu_i).

The diagonal equality follows from the separate indicator-variance theorem. The caller does not supply the desired row-sign conclusion: it is obtained from Prefix.lean. The exact pair identity is still an explicit arithmetic input.

The file also proves the ordinary denominator-free bound

    mu^2 * P(W=0) <= Var(W).

It does not claim that this alone excludes every exceptional endpoint.

### 3. Integer witness certificate

IntegerWitness.lean works with an arbitrary finite list of integers. Let

    K = number of outcomes,
    S = sum W,
    T = sum W^2,
    Z = number of zero outcomes,
    E_k = T - (2k+1)S + K*k*(k+1).

It proves

    Z*k*(k+1) <= E_k,
    E_k < k*(k+1)  ==>  Z=0.

The implemented conclusion is exactly that zero is absent from the input list. No asymptotic density premise is substituted for the finite inventory. If E_k=0, every outcome lies in {k,k+1}.

Applications normally take k>=1. The proofs hold for integer k and integer outcomes; nonnegative outcomes are not needed for the algebra. Consecutive integer roots are essential.

A classical arithmetic fixture is the complete modulo-30 inventory of six consecutive positions: K=30, S=48, T=84, giving E_1=0. Its role is regression evidence, not a priority claim.

### 4. Arithmetic exchange donor

See ../exchange/README.md. Blocker.lean proves actual gcd displacement, unique divisor ownership, simultaneous admissibility, an explicit two-factor blocker bound, and a positive two-blocker exchange numerator.

The exchange model is an arbitrary admissible set. It is not the greedy history in #460. A rough endpoint is already compatible with every earlier greedy endpoint and the anchor, so a hypothetical missing rough endpoint cannot simply be inserted into a genuine greedy run to derive a new contradiction. The repository's existing Finite.rough_forced already contains that standard mechanism.

## Certified bridge ledger and exact walls

| Bridge | Supplied by this package | Still needed for the actual #460 sieve |
| --- | --- | --- |
| Divisor coefficients to signed prefixes | Exact modular remainder identity and Abel transport | Construct the canonical coefficients from distinct primes and prove normalization in Lean |
| Signed rows to variance | Literal finite-law assembly; no assumed row-sign conclusion | Prove the actual CRT pair law, nested cutoff interpretation, and effective-weight monotonicity for the target inventory |
| Moments to pointwise finite survival | Integer quadratic certificate | Obtain complete S,T and prove the strict threshold at the same endpoints; truncated primes do not certify omitted obstructions |
| Rough blocker geometry | Actual gcd displacement and injectivity | Prime-based/Finset transport and full finite weight accounting |
| Exchange to greedy divergence | No such bridge asserted | A genuine greedy-preserving argument or an obstruction to the weighted owner cover on bounded-cost endpoints |

## Falsifiers and kill conditions

- Drop nonnegative divisor coefficients: terms (q,c)=(1,2),(2,-2) have mass=1, but the H=1 prefix is +1.
- Drop decreasing effective weights: parity indicators with weights (1,1/4,1) have variance 49/64 while the diagonal is 33/64.
- Drop nested cutoffs, consecutive offsets, invertible progression steps, or coprime prime factors: check.py supplies independent exact failures.
- Replace the strict integer certificate by a weak inequality: W=[0,1,2], k=1 gives E_k=2=k(k+1) and contains zero.
- Drop integrality: one outcome 0 and eight outcomes 3/2 have total (W-1)(W-2)=0 despite a zero.
- Omit a live prime: the six positions 114,...,119 contain one survivor coprime to 30 and none coprime to 210. A successful modulo-30 certificate does not survive the omitted prime 7.
- Promote roughness alone to profitable exchange: at n=30031, m=30030, six pairwise-coprime blockers have reciprocal cost 173/168>1. The exchange loses 5/168.

Kill a proposed application if it changes the endpoint family, omits live prime obstructions, assumes the covariance row sign rather than proving it, or treats a weighted optimizer as the greedy scan.

## Duplicate and license record

The signed-prefix method is already written in this repository's research/FullVarianceLogShells.md and research/ShortIntervalsAndProperTail.md. The current contribution is a finite formal certificate and explicit bridge composition, not a discovery claim for that written method.

The finite wheel endpoint and forced-rough compatibility are classical/donor fixtures. The quadratic integer certificate is an elementary discrete moment mechanism; its usefulness here does not establish literature novelty.

The repository is MIT-licensed. These modules were authored for this branch using Lean core APIs. Mathematical statements, source licensing, and priority clearance are separate questions. No Palomar submission or bounty claim is made.

## Reproduce the evidence

With the repository-pinned Lean toolchain:

    python3 research/signed-sieve/audit.py
    python3 research/signed-sieve/check.py
    python3 -O research/signed-sieve/check.py
    node research/exchange/check.mjs

The audit compiles four exact source files, checks all 34 named declarations, and rejects any transitive axiom outside propext/Classical.choice/Quot.sound. It records compiler identity, per-source SHA-256, declaration lists, and exit codes in /tmp/erdos460-certificate-audit/audit.json. The workflow uploads those logs and fingerprints.

The Python checker uses original gcd events over complete finite periods and exact Fraction arithmetic. Its explicit exceptions remain active under python -O. The exchange checker independently enumerates admissible endpoint sets and uses BigInt-scaled reciprocal weights.

Proof status comes from successful exact-source compilation and the corresponding commit's CI. Test counts alone are not proof, and a proposed bridge never inherits the proof status of its source theorem.
