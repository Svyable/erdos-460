# Centered rough reciprocal sums in the profinite model

2026-12-06. Written proof candidate, AI-assisted research with Sven Hardy Benson. No Lean certification, independent referee review, or novelty claim. Builds on the finite CRT second-moment calculation in [NoAtomAtZero.md](NoAtomAtZero.md), but considers the forced rough component, not the proper sum.

## Results

Let X be Haar-uniform in the profinite integers. Put I_d(X)=1 if X-d avoids every prime <=d, and 0 otherwise. Define

    R_D(X) = sum_{1<=d<=D} I_d(X)/d,
    m_D = sum_{1<=d<=D} (1/d) product_{p<=d}(1-1/p).

All primes in products are prime integers. The empty product is 1. We prove that R_D-m_D converges almost surely and in L1 to a finite integrable random variable W. More precisely, if B_j is the sum on 2^j<=d<2^(j+1), then

    sum_{j>=0} E |B_j-E B_j| < infinity.                 (1)

Consequently R_D ~ exp(-gamma) log log D almost surely, by the classical Mertens product theorem. For the actual finite-input rough sum R(n) through offset n-1, this implies divergence in natural density (and hence the same for both full greedy sums), not pointwise divergence. A quantitative finite-input corollary below gives a lower scale of log log log N with an arbitrarily slowly diverging additive error in probability over n<=N.

The centered statement is about the profinite process and fixed-cutoff periodic approximations. It does not assert convergence of the centered *full* finite-input rough sums through n-1. Density-one divergence has antecedents, including Sven Hardy Benson's earlier spectral-sieve work (https://erdos460paper.lovable.app/); the purpose here is a different elementary fluctuation argument, not a priority claim.

## 1. Condition on small primes

Consider D=2^j, large, and the block D<=d<2D. Set Y=floor(sqrt(log D)), M=product of primes <=Y, and condition on every residue X mod p for p<=Y. Eventually Y>=2, Y<D and M<=Y^Y<=D^(1/4). The allowed residues modulo M form a set A of cardinality phi(M), regardless of the conditioning. In each class a in A there are h>=floor(D/M)>=D^(3/4)/2 offsets in the block; their differences are M times differences of consecutive integer indices.

For an allowed d, define alpha_d=product_{Y<p<=d}(1-1/p). Its conditional survival probability is alpha_d; define w_d=alpha_d/d. On the block these weights are decreasing. They have maximum/minimum ratio at most 4, since

    alpha_(2D)/alpha_D >= product_{D<k<=2D}(1-1/k)=1/2.

Also alpha_(2D)>=1/sqrt(2D+1), by taking the product over all odd integers 3,...,2D+1 and using (2k)^2 >= (2k-1)(2k+1), as in NoAtomAtZero.md.

Write S_a=sum_{d in class a} I_d/d and mu_a=sum_{d in class a} w_d. These are conditional on the small prime residues. We bound the conditional variance relative to mu_a^2.

## 2. Weighted second moment on one progression

For distinct d,e in this class, primes between Y and min(d,e) contribute the ratio

    E[I_d I_e]/(alpha_d alpha_e)
       <= F(|d-e|/M),
    F(t)=product_{q>Y, q|t}(1+1/(q-1)).

Indeed if their residues coincide mod q the factor is q/(q-1), otherwise (1-2/q)/(1-1/q)^2<=1. Primes between the smaller and larger cutoffs contribute ratio exactly one; primes >Y do not divide M. Extending the product to all q dividing t only increases the bound.

For h consecutive indices, expanding F(t)-1 over nontrivial squarefree divisors of t and using the ordered-pair bound in NoAtomAtZero.md gives

    sum_{u!=v} [F(|u-v|)-1]
       <= h(h-1) [product_{q>Y}(1+1/(q(q-1)))-1]
       <= h(h-1)(exp(1/Y)-1).

The ordered-pair bound is # {(u,v):u!=v, a|(u-v)} <= h(h-1)/a: count 2 sum_{k=1}^{floor((h-1)/a)} (h-ak) and group decreasing weights in blocks of a. The infinite product is only a finite-product majorant, by log(1+x)<=x and sum_{k>Y} 1/(k(k-1))=1/Y.

The diagonal part of Var(S_a) is at most sum alpha_d/d^2 <= h alpha_D/D^2. Since mu_a>=h alpha_(2D)/(2D)>=h alpha_D/(4D), its ratio to mu_a^2 is at most 16/(h alpha_D). Off-diagonal covariances are at most w_d w_e(F-1), whether or not the actual covariance is negative. As max w_d/min w_d<=4, their total divided by mu_a^2 is at most 16(exp(1/Y)-1). Thus uniformly over the conditioning and the allowed class,

    Var(S_a | small residues) <= eta_D^2 mu_a^2,
    eta_D^2 = 16[2 sqrt(2D+1)/D^(3/4) + exp(1/Y)-1].

In particular eta_D=O(D^(-1/8)+Y^(-1/2)). No independence between different allowed classes is asserted or required.

## 3. Aggregate classes and remove conditioning

Let B be the whole block and mu its conditional mean. By the conditional triangle inequality (or Minkowski),

    E[|B-mu| | small residues] <= sum_{a in A} eta_D mu_a
                               = eta_D mu.

Averaging gives E|B-mu|<=eta_D E B. The conditional mean itself is almost deterministic. For any two residue classes mod M, the sums of the decreasing nonnegative weights w_d over them differ by at most w_D: their ordered offsets interlace, so the differences telescope, allowing at most one unmatched endpoint. Thus each class differs from the average of all M class sums by at most w_D. There are exactly phi(M) allowed classes, and the unconditional expectation is phi(M)/M times the sum of all w_d, by CRT. Hence uniformly

    |mu-E B| <= phi(M) w_D <= M/D <= D^(-3/4).

The elementary finite Euler product inequality gives product_{p<=d}(1-1/p)<=1/H_d, where H_d=sum_{k<=d}1/k. Therefore E B<=1/H_D, because there are D offsets each of weight at most 1/D. We obtain

    E |B-E B| <= eta_D/H_D + D^(-3/4).

For D=2^j, H_D >= log(D+1), Y is asymptotic to sqrt(log D), and the right side is O(j^(-5/4)) plus exponentially decreasing terms. The finitely many small blocks are bounded. This proves (1).

## 4. Almost sure and L1 convergence

By Tonelli, the sum of the absolute centered full-block contributions is finite almost surely and in L1. Thus the centered rough prefix converges along dyadic block endpoints. For an incomplete block its centered contribution has absolute value at most B_j+E B_j, since the weights are nonnegative. By (1), B_j-E B_j tends to zero almost surely and in L1; also E B_j tends to zero. The incomplete-block error therefore tends to zero in both senses. This gives convergence for all D.

By Mertens' classical product theorem, product_{p<=d}(1-1/p) ~ exp(-gamma)/log d. Weighted summation and the integral test show m_D ~ exp(-gamma) log log D as D goes to infinity. Hence the stated almost-sure divergence and leading asymptotic. Mertens is needed here only for the deterministic centering growth, not for (1) or the centered convergence.

## 5. Actual finite inputs and a slowly growing cutoff

For n>D, the forced rough sum through D equals R_D(n mod Q_D), where Q_D=product_{p<=D}p. Each integer residue modulo Q_D has its usual uniform Haar weight; all tests are exactly congruence tests. For fixed D, natural frequencies of such prefixes are their Haar probabilities. Since R_D increases to infinity almost surely, for each fixed T and epsilon>0 choose D with Pr(R_D<=T)<epsilon. The full rough sum R(n)>=R_D(n) for n>D, so limsup_N #{n<=N:R(n)<=T}/N<=epsilon. This proves divergence in natural density.

More quantitatively, take D=D(N)=floor(log N/(4 log log N)) for sufficiently large N. Then Q_D<=D^D<=N^(1/4). For any event on residues mod Q_D, the empirical frequency up to N differs from Haar probability by at most Q_D/N, simply by counting complete periods and the remainder. Removing n<=D costs at most D/N.

Centered L1 convergence implies C=sup_D E|R_D-m_D|<infinity. Markov and the monotone prefix lower bound now give, for every K>0,

    (1/N) #{n<=N : R(n)<m_D-K}
        <= C/K + Q_D/N + D/N.

Here m_D ~ exp(-gamma) log log log N. In particular, for every fixed epsilon>0, the fraction with R(n)<(exp(-gamma)-epsilon) log log log N tends to zero (the assertion for epsilon>=exp(-gamma) is trivial). Both greedy conventions contain every rough offset, so this lower bound holds for both full truncated sums. This is weaker than a log log N typical lower scale, but uses only the exact finite periodic model and the proved fluctuation bound; no approximation to the full growing-cutoff sieve is being smuggled in.

## Scope and formalization

Key independent targets: weighted same-progression second moment; interlacing estimate for monotone weights across residue classes; dyadic summability and finite-cutoff transfer. No new Lean theorem is claimed. This analysis does not establish a pointwise lower bound for all sufficiently large n, a full finite-input centered limiting law, or the absence of exceptional subsequences. The original problem https://www.erdosproblems.com/460 remains open in this work. For antecedents see https://www.erdosproblems.com/forum/thread/460 and Banks–Ford–Tao, *Large prime gaps and probabilistic models*, https://arxiv.org/abs/1908.08613 (random residue sieve). The use of their model does not require their prime-gap theorems. Mathematical priority of the centered statement has not been investigated exhaustively.
