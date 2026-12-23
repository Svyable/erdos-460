# Actual prime-offset path ledger at one n

Written theorem plus Lean candidate of the actual least-blocker map and boundary budget. Existing #306/#307/#311 already establish generic owner/gap charging; not re-claiming those. This connects the generic path budget to the real prime-offset graph, not the full greedy graph. No pointwise divergence claim.

For n≥2A and A≥3 let P be the primes A≤p<2A with p∤n. Let m=|P|. A prime offset p is rough when every prime divisor of n−p exceeds p (including n−p=1). Otherwise let q be the least prime divisor of n−p. Because p∤n, q≠p. If q≥A, q is itself in P: if q divided n then q would divide p and, as both prime, equal p, contradiction. Put the directed edge q→p for precisely these internal targets. Otherwise the nonrough offset is an external root. A rough offset is a rough root. Let r be the combined number of roots and E=m−r.

**Actual boundary:** shell width is smaller than q, so n mod q=p−q uniquely determines p. Thus each vertex has at most one predecessor and successor; all edges increase. Finite paths are disjoint. Even more simply, let T be the internal targets and O their unique predecessors. Then the edge gap sum is Σ_T p−Σ_O q = Σ_(P∖O) p−Σ_(P∖T) q ≤ r(A−1) since both complements have r members in the shell. This is a direct finite accounting identity, not a conditional path assumption.

**Height pincer (written):** every edge gap δ=p−q is a positive even integer, and q divides n−δ. If a gap occurs bδ times, its distinct prime predecessors in P have product dividing n−δ. Therefore A^bδ≤n−δ, and bδ≤B=floor(log n/log A). Counting distinct even gaps from the bottom, the i-th ordered edge gap is at least 2ceil(i/B). Hence

    r(A−1) ≥ 2 Σ_(i=1)^E ceil(i/B) ≥ E²/B + E.

The last gap is exactly r0(B−r0)/B for E=Bq0+r0 with 0≤r0<B. Or improve the bound using actual capacities bδ=#(q∈P:q | n−δ) independently for each allowed δ, sorted by increasing δ. This is an exact same-endpoint inequality. It prices both rough and external roots, not rough roots alone. Even if we could eliminate all external roots, the lower bound on rough counts at many shells remains too weak to certify divergent reciprocal mass; the problem stays open.

The candidate Lean declarations `pred_mem_shell`, `pred_injOn`, `actual_shell_budget` and `gap_power_capacity` verify the real finite map, telescoping boundary and divisor power capacity. The gap histogram sorting inequality is written-only in this snapshot. Exact independent checker uses the actual least prime factor, no greedy approximation, and verifies path degrees, boundary, per-gap capacities and both inequalities for all n≤20,000 and each full dyadic shell A=4..256. Do not use this as a claim about general (i)/(iii).
