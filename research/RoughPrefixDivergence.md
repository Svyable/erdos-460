# Weighted random-sieve reduction for full #460 divergence on a density-one set

Written proof candidate, 2026-12-06. Not yet formalized. Li's #1210 work
already provides stronger normal-order results; this is a different,
shorter reduction that only needs classical Mertens' product theorem,
finite CRT and weighted pair correlations, not the long beta sieve.
It does not address every input n.

## Claim

For either initial convention, write R_D(n) for the weight of rough
offsets 1<=d<=D with d<n. For every fixed real B,

    lim_{N->infinity} N^(-1) #{n<=N : fullWeight(n) <= B} = 0.

More strongly, on Haar-uniform profinite residues, the rough prefix
R_D increases to infinity almost surely, and
R_D / log log D -> exp(-gamma) in probability. These are statements
about the profinite growing prefix, not a normal-order assertion at
cutoff D=n. The latter is known via the stronger analytic route.

## 1. Condition on small-prime residues

Fix an integer Y>=2, and M=product of primes <=Y. Condition on any
residues X mod q for q<=Y. There are exactly phi(M) classes a mod M
for which a differs from X mod q for every q<=Y. For d>Y in an
allowed class let I_d indicate X-d has no prime divisor <=d.
The conditional mean is

    alpha_d = product_{Y<q<=d}(1-1/q) = V(d)/V(Y).

For each class, set W_a(D)=sum_{Y<d<=D, d=a mod M} I_d/d and
mu_a(D)=E W_a(D). Mertens' product theorem V(d)~exp(-gamma)/log d
gives mu_a(D)~exp(-gamma)/(M V(Y)) log log D, by harmonic
summation on a fixed arithmetic progression. For example, write
d=a+Mj, and compare 1/(d log d) with 1/(M j log j).
The weights w_d=alpha_d/d are decreasing in d.

## 2. Weighted pair correlation bound on one progression

For distinct d<e in the same class, write e-d=M t. At primes
Y<q<=d the normalized joint probability factor is q/(q-1) when
q divides t, and at most 1 otherwise. At primes d<q<=e only e has
a constraint, hence the normalized factor is 1. Thus

    E I_d I_e <= alpha_d alpha_e F(t),
    F(t)=product_{q>Y, q|t}(1+1/(q-1)).

This is the same divisor expansion as in NoAtomAtZero.md, now
weighted and with different cutoffs for the two offsets. Expand
F(t)=sum_{s|t} g(s), where g(s)=product_{q|s}1/(q-1) for squarefree
s with all prime factors >Y, and zero otherwise.

For any nonnegative decreasing finite sequence w_1,...,w_h and
integer s>=1,

    sum_{i<j, s|(j-i)} w_i w_j
      <= (1/s) sum_{i<j} w_i w_j.

Indeed, for each fixed i, group the positive differences into
consecutive blocks of s. In every full block, all s weights
w_{i+t} are at least the last one, the weight at the unique
multiple of s in that block. The incomplete block contains no
multiple of s. Multiply by w_i and sum i. Therefore

    sum_{d<e} w_d w_e F((e-d)/M)
        <= exp(1/Y) sum_{d<e} w_d w_e,

since sum_s g(s)/s=product_{q>Y}(1+1/(q(q-1)))<=exp(1/Y)
by the telescoping bound over all integers >Y. The expansion is
finite at any finite cutoff; extending the sum only gives an
upper bound.

The diagonal contribution is bounded by sum_{d>=1}1/d²<=2.
Consequently

    Var(W_a(D)) <= 2 + (exp(1/Y)-1) mu_a(D)^2.

No independence between the allowed progression classes is
assumed or needed.

## 3. Sum classes, then remove the conditioning

Let W(D)=sum_{allowed a} W_a(D), mu(D)=sum_a mu_a(D). By the
triangle inequality in the finite L2 space,

    sqrt(Var(W(D))) <= sum_a sqrt(Var(W_a(D)))
       <= sqrt(2) phi(M) + sqrt(exp(1/Y)-1) mu(D).

For fixed Y and D->infinity, each class mean diverges, and

    mu(D) ~ exp(-gamma) log log D,

since phi(M)=M V(Y). The omitted rough offsets d<=Y have
total weight at most H_Y. There are finitely many possible
conditioned residue vectors, so all asymptotics are uniform
over them at fixed Y. Chebyshev gives, for every eta>0,

    limsup_{D->infinity} Pr(|R_D/log log D-exp(-gamma)|>eta)
       <= C_eta (exp(1/Y)-1).

Take Y->infinity. This proves the stated convergence in probability
and, since R_D is increasing, almost-sure divergence: for any fixed
B, Pr(lim R_D<=B)=lim Pr(R_D<=B)=0. No Borel-Cantelli assumption
or unproved independence is needed.

## 4. Transfer back to integers

For fixed D the rough-offset predicate through D depends only on
n modulo the product of primes <=D, once n>D. Its natural frequencies
therefore equal the finite CRT frequencies. Every rough offset is
forced in both greedy conventions. Hence for every B,

    limsup_{N->infinity} #{n<=N:fullWeight(n)<=B}/N
      <= Pr(R_D<=B).

Take D->infinity. This proves density-one divergence of the full and
rough sums without importing any sharp average-order theorem.

The order of limits is essential. This argument does not prove
pointwise divergence, nor can one replace D by n in the CRT transfer.

## Formalization scope and sources

SieveMoments.lean isolates exact weighted first and second moments in
finite residue spaces, building on the already audited SieveCounts.lean.
Outstanding: weighted block-pair estimate, finite divisor expansion,
Mertens product limit and CRT transport. No analytic hypotheses are
installed as axioms for unconditional certification.

Prior art: Eric Li, https://arxiv.org/abs/2606.17955 (stronger
normal-order theorem for #1210 and its self-rough construction);
Banks, Ford and Tao, https://arxiv.org/abs/1908.08613 (random
residue-class sieve); Mertens' theorem, e.g.
https://terrytao.wordpress.com/2013/12/11/mertens-theorems/.
No priority claim for density-one divergence or random-sieve moments.
