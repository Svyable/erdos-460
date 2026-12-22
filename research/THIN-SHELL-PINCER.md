# Thin-shell and large-label closure cuts

Use the exact even anchor s in {0,1}, with n-s even. A distant probe
has prime p at offset a=s+p and an earlier blocker m=n-b. Every
prime q dividing both translates satisfies a-b>=14q, and q is odd.
All blocked probes for a fixed q have the same phase modulo 2q.

**Thin shell (written; independent finite controls).** In X<p<=3X/2, X>=2, necessarily 7q<=X.
Distinct probes in one fibre are separated by 2q. Inject them
into quotient bins floor((p-X)/(2q)), so the cardinality is at
most floor(X/(4q))+1. Therefore

    sum(1/(s+p)) <= 1/(4q)+1/X <= 11/(28q).

The union of fibres covers the distant shell. There is no assumption
that different blocker primes give disjoint fibres. This yields a
per-shell, not global, contraction. Summing without a reuse budget
is invalid (LongReturnTrap on the base also kills any fixed-return
cutoff at arbitrary finite endpoint heights).

## Height-limited large labels (finite Lean theorem)

This is a genuinely cross-shell cut, not another fixed-return lemma.
Let n<=2^K, D<n-s and L>=1. For an earlier chosen owner m=n-b
(include b=0 as the anchor), a prime q dividing m is called large
relative to its owner if q>=L(b+1).

For each fixed m and q, all later blocked offsets through s+D have
a=b+jq with 1<=j<=s+D, and distinct offsets give distinct j.
Hence their entire reciprocal mass, in *all shells together*, is
at most H_(s+D)/q. This uses no approximation of prime distribution.

For each m, its distinct primes q>=L(b+1) have product dividing m,
so there are at most K of them. Their reciprocal weight is at most
K/(L(b+1)). Thus the union bound over all owners gives

    total mass of distant probes with some large relative blocker
    <= (K * H_(s+D) / L) * (1 + F(n)).

The anchor contributes 1, and the other owners contribute
sum 1/(b+1)<=sum 1/b=F(n). With K=ceil(log_2 n) and L=K^3,
H_(s+D)<=1+log n<=K+1, making the large-relative-label contribution
o(1) on any bounded-full subsequence. This controls arbitrary repeated
shells for this precise large-label range. It leaves the real wall:
distant source mass blocked by primes small relative to their
owner offset (q<L(b+1)), i.e. delayed ownership. The exact finite bound is the endpoint `Erdos460.LargeLabel.large_probe_mass`. The asymptotic specialization above is written; no claim of (i)/(iii) closure. The earlier max-share moving-centre sieve is a separate
written exclusion of a fixed initial owner segment; composing these
on the same probes is a next step.
