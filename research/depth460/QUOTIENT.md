# Quotient mirror for actual greedy visits (#460)

A new exact two-sided transport for the positive anchored greedy scan.
It concerns (i) via recovery, not a proof of (iii): later visits are
proper, not rough.

Let p be prime and n=r+pm, 1<r<p. The p-visits are a_k=r+pk for k≤K
with a_K<n. The exact failed-prefix equivalence is:

    all visits a_k, 0≤k≤K, are rejected
    iff
    for each k there is a prime q≠p dividing m−k, with an
    already selected owner b<a_k satisfying q | n−b.

Indeed n−a_k=p(m−k). If q=p were the rejecting prime, its owner
would itself be an earlier visit; writing a_k−b=pℓ yields
b=a_(k−ℓ), impossible. Therefore q≠p cancels from the product.
Conversely the earlier owner with q|m−k gives a common divisor.

The Lean declaration failed_prefix_iff proves both directions. The
untimed relaxation projects these congruences to a Jacobsthal
cover on the consecutive quotient interval [m−K,m]. In particular
one quotient free of the support of all earlier selected translates
(except p) forces recovery by visit K (quotient_escape). The support
contains the zero anchor if present.

If no support prime q≠p is at most K, every blocker can hit at most
one quotient. Then K+1 failed visits force K+1 distinct primes
(distinct_blocker_budget). This isolates one exact input for a
height-budget argument, since all those primes must divide selected
translates. It is NOT a bound on the number of owners: one owner can
carry many prime factors.

The untimed converse fails: n=17,p=3,r=2,m=5,K=1. Both quotients
5 and 4 are covered by support available before the final visit
(owners 2 and 1 respectively), but offset 2 is accepted. Timing is
essential. The theorem timing_control certifies this witness.

Source bridge: standard Jacobsthal covering formulation, see Kevin
Ford's [sieve lecture notes](https://ford126.web.illinois.edu/sieve2023.pdf)
§8 and the [sparse support bound](https://itsdavis.com/solved-conjectures/results/erdos-ruzsa-prime-covers/sparse-gaps/)
(the latter is a written external lead, not replayed). This does not
assume an external conjecture or import donor proof code.

Exact wall: use actual integer height to control the quotient-cover
support and its small-prime cost uniformly across p. The generic
Jacobsthal gap estimate alone is insufficient, and a bound on later
visits does not give rough divergence.

Ten standard-only axiom audits, Lean 4.36.0 warning-fatal build,
independent kernel replay, Python 645,282 exact visits through n=1600
including 434,165 rejects. Deliberately reversed acceptance at n=17
must be rejected. No full (i)/(iii) or literature-priority claim.
