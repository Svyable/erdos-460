# One maximum charge per actual owner

**Finite theorem.** Write L(t) for the floor of log base 2 of t. Use any positive integer R and any list of distinct owners b of one endpoint n. For each b choose one incident row with target p and legal blocker q. Thus q is prime, tau(q)=b, R <= q, Rq < p <= n. The same row may be chosen by different owners. Then

    R sum_b L(p_b)/p_b <= 8 L(n).

[Parent #182](https://github.com/Svyable/erdos-460/tree/a48a41bcfd112591cb1d318bf2e19aae8ca4d99f/research) supplies the Legal predicate. The bound holds even with arbitrary tau, since only its single-valuedness is needed to get distinct q. The owner-cut induction in the parent needed simplification of its empty-set induction hypothesis under Lean 4.36.0. This child repairs that line. No power to create or assign new owners is assumed.

## Proof and scope

**Lean.** For any list of distinct primes q, the sum of L(q) over q dividing k is at most L(k). Their product divides k. Sum over 1 <= k <= n and reverse the summation to get

    sum_q floor(n/q) L(q) <= n L(n).

For p > Rq, put d = floor(p/(Rq)). Then p < (d+1) Rq <= 2^d 2^(2L(q)+2), so L(p) <= d+2L(q)+1 <= 4d L(q). Consequently Rq L(p) <= 4p L(q). Since n <= 2q floor(n/q), the result follows after clearing denominators. The Lean theorem distinct_owner_tickets takes any common integer scale D and any weights satisfying p*w_b <= D*L(p). For the displayed rational bound take D a common multiple of all p_b. Zero tickets can be omitted.

**Written consequence for #170 and #182.** At the fixed endpoint let X=log n, J=floor((log X)^2), R=floor(X^(1/4)) and Z=X^A for fixed A>=1. A row in a dyadic block (P,2P] has normalized weight (log P)(log Z)/(Jp). Use the maximum over ALL its incident rows at each owner, once across all blocks. Since log P <= log p <= 2(log 2)L(p) and q>Z>=R eventually,

    sum_b M_b <= 16(log Z) X/(JR) = O_A(X^(3/4)/log X) = o(X).

This is pointwise. No bounded-cost premise, prime number theorem, prime counting input, sieve estimate or lower supply is used. The same argument retires any K tickets per owner with K=o(RJ/log Z), by applying it in K layers. If a legal assignment has total normalized demand at least cX, rows at owners receiving at most K such tickets therefore contribute o(X). In particular almost all its mass must reach owners serving more than K/J distinct target primes when each target has at most J slots. That conclusion uses the supply hypothesis explicitly.

The global slot assignment in [WeightedOwnerCuts.md](WeightedOwnerCuts.md) bounds minimum whole-row excess minus fractional excess by the sum of these maxima. This comparison is written, as is the conversion to real logarithms. Use the global slots across all blocks, with a single tariff per owner. The estimate does not bound a sum of blockwise maxima. [#170 at d3273505](https://github.com/Svyable/erdos-460/blob/d327350599674839c2bc544013d803aba396c6e7/research/FractionalOwnerRounding.md) gives a different, quantitatively sharper conditional estimate for blockwise rounding via a localized sieve. No novelty claim for the classical rounding theorem.

**Falsifier.** At n=13, row (5,0) hits 3, blocked by q=2 at offset 1. With R=Z=1, D=5, a ticket weighs 2. Repeating that ticket 61 times gives 122 > 120. It violates distinctness, and is not a list of 61 distinct demands. Actual anchored and unanchored n=6, full scans to 450 and the Y=19 prefix are checked independently.

**Exact wall.** No bound here on the total repeated load or the maximum fractional Hall deficit. On a hypothetical unbounded sequence with full anchored W(n)<=C, the entire owner set already has deficit at least D(n)-CX/sqrt(log X), where D(n) is total normalized demand. Ruling out this situation on the actual arithmetic histories is the unresolved pointwise step. Neither alternative of #460 follows.

Reproduce with `bash research/check-prime-ticket.sh` in the pinned Lean 4.36.0 repository. The script builds four modules in a fresh directory, audits seven named declarations and checks the gcd replay in normal and optimized Python.
