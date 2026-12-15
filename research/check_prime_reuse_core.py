#!/usr/bin/env python3
"""Exact finite legal-label peeling. No asymptotic supply is tested."""
from fractions import Fraction
from math import gcd

def require(ok, message):
    if not ok:
        raise AssertionError(message)

def factors(v):
    out, q = [], 2
    while q*q <= v:
        if v % q == 0:
            out.append(q)
            while v % q == 0:
                v //= q
        q += 1
    if v > 1:
        out.append(v)
    return out

def actual(n):
    selected = [0]
    for d in range(1,n):
        if all(gcd(n-d,n-b) == 1 for b in selected):
            selected.append(d)
    tau, independent = {}, []
    for d in range(n):
        ps = factors(n-d)
        if all(q not in tau for q in ps):
            independent.append(d)
            for q in ps:
                tau[q] = d
    require(selected == independent, ("independent full scans",n))
    return selected,tau

def graph(n,tau,Z,R,J=4):
    rows = {}
    for p in range(2,n):
        if factors(p) != [p] or n % p == 0:
            continue
        for j in range(min(J,n//p)):
            d,c = n%p+j*p,n//p-j
            if not (0 < d < tau[p]) or gcd(c,n) != 1:
                continue
            ps = factors(c)
            if any(q <= Z for q in ps):
                continue
            legal = {q for q in ps if q != p and 0 < tau[q] < d and R*q < p}
            if legal:
                for q in legal:
                    require((d-tau[q]) % q == 0, ("actual progression",n,p,j,q))
                rows[p,j] = legal
    if Z >= J:
        for q in set().union(*rows.values()) if rows else set():
            targets = [p for p,j in rows if q in rows[p,j]]
            require(len(targets) == len(set(targets)), "rough label has distinct targets")
    return rows

def weight(row):
    p,_ = row
    return Fraction(p.bit_length()-1,p)

def long_period_core(n,rows,tau,R,K):
    """Delete every short-edge row first, then peel complete neighborhoods."""
    core = {r:qs for r,qs in rows.items()
            if all((n % r[0]+r[1]*r[0]-tau[q])//q > R for q in qs)}
    while core:
        labels = set().union(*core.values())
        bad = {q for q in labels if sum(q in qs for qs in core.values()) <= K}
        if not bad:
            break
        core = {r:qs for r,qs in core.items() if not qs.intersection(bad)}
    return core

def least_fixed_corridor_failure(limit):
    """Least n for exactly (J,Z,R,K)=(4,5,1,1); no wider minimum claimed."""
    for n in range(2,limit+1):
        _,tau = actual(n)
        core = long_period_core(n,graph(n,tau,5,1,4),tau,1,1)
        for (p,j),qs in sorted(core.items()):
            a = n % p+j*p
            for q in sorted(qs):
                d = (n-a)//q
                if tau[q]+3*q > a and all(tau[t] < a for t in factors(d+1)):
                    return n,(p,j,q,a,d),core
    return None

def peel(n,rows,tau,R,K):
    remaining = set(rows)
    labels = set().union(*rows.values()) if rows else set()
    initial = {q:sum(q in rows[r] for r in remaining) for q in labels}
    processed,batches,cascades = [],[],0
    while True:
        candidates = []
        for q in labels:
            batch = {r for r in remaining if q in rows[r]}
            if 0 < len(batch) <= K:
                candidates.append((q,batch))
        if not candidates:
            break
        q,batch = min(candidates)
        require(q not in processed, "prime processed twice")
        cascades += initial[q] > K
        load = sum(map(weight,batch),Fraction())
        require(n*R*load <= 8*K*(n//q)*(q.bit_length()-1),
                ("per-prime floor budget",n,q))
        processed.append(q)
        batches.append(batch)
        remaining.difference_update(batch)
        require(all(q not in rows[r] for r in remaining), "full neighborhood deletion")
    removed = set(rows)-remaining
    loss = sum(map(weight,removed),Fraction())
    require(sum(map(len,batches)) == len(removed), "each removed row charged once")
    require(R*loss <= 8*K*(n.bit_length()-1), ("global budget",n,R,K))
    require(all(not rows[r].intersection(processed) for r in remaining),
            "complete original neighborhoods survive")
    for q in labels:
        degree = sum(q in rows[r] for r in remaining)
        require(degree == 0 or degree > K, "terminal core")
    # Complete cuts keep the original Legal graph and actual owners.
    # Co-owner labels are never treated as new owner vertices.
    owners = {tau[q] for q in labels}
    cuts = [owners, {b for b in owners if b <= 3}, {b for b in owners if b % 3 == 0}]
    for U in cuts:
        forced = {r for r in rows if all(tau[q] in U for q in rows[r])}
        original = sum(map(weight,forced),Fraction())
        core = sum(map(weight,forced.intersection(remaining)),Fraction())
        cap_original = sum((Fraction(1,b) for b in U),Fraction())
        cap_core = max(Fraction(),cap_original-Fraction(1,2))
        lhs = max(Fraction(),original-cap_original)
        rhs = max(Fraction(),core-cap_core)+loss
        require(lhs <= rhs, "capacity-monotone complete-cut transfer")
    return len(processed),len(removed),len(remaining),cascades,len(cuts)

def main():
    cases = inputs = labels = removed = retained = cascades = cuts = 0
    for n in range(2,501):
        _,tau = actual(n)
        for Z,R in [(1,1),(2,1),(5,2)]:
            rows = graph(n,tau,Z,R)
            inputs += len(rows)
            for K in [0,1,2,4]:
                a,b,c,d,e = peel(n,rows,tau,R,K)
                labels += a
                removed += b
                retained += c
                cascades += d
                cuts += e
                cases += 1
    _,tau = actual(107)
    require(tau[3] == tau[5] == tau[7] == 2, "actual co-owner control")
    rows = graph(107,tau,1,1)
    require(3 in rows[31,0] and 5 in rows[19,0] and 7 in rows[13,1],
            "three legal labels share actual owner 2")
    _,tau116 = actual(116)
    rows116 = graph(116,tau116,1,1)
    q3 = {r for r in rows116 if 3 in rows116[r]}
    q5 = {r for r in rows116 if 5 in rows116[r]}
    require(tau116[5] == 1 and tau116[3] == 5, "cascade actual chronology")
    require(q3 == {(7,1),(11,1),(17,3),(19,3),(31,0)}, "cascade initial degree five")
    require(q5 == {(7,1),(17,1),(19,1)}, "cascade first degree three")
    require(len(q3-q5) == 4 and len(q3|q5) == 7,
            "one pass removes three; iteration removes seven at K=4")
    core107 = graph(107,tau,5,1)
    require(core107 == {(13,1):{7},(11,2):{7}}, "actual two-target reuse core")
    require(peel(107,core107,tau,1,1)[:3] == (0,0,2),
            "degree-one peeling leaves both target rows")
    hit107 = 107 % 13 + 13
    central107 = (107-hit107)//7
    require(hit107 == 16 and central107 == 13, "corridor row identity")
    require(tau[2] == 1 and tau[7] == 2 and
            all(tau[q] < hit107 for q in factors(central107+1)),
            "first adjacent cofactor has no future prime")
    require(tau[7]+3*7 > hit107,
            "two target primes do not supply a three-period deadline")
    # The stronger control survives BOTH reductions. The exhaustive finite
    # minimum refers only to the stated complete graph and cutoffs.
    first_failure = least_fixed_corridor_failure(106)
    require(first_failure == (106,(13,1,7,15,13),{(11,2):{7},(13,1):{7}}),
            ("least fixed-parameter long-period core falsifier",first_failure))
    selected106,tau106 = actual(106)
    require(selected106 == [0,1,3,5,9,17,23,27,33,35,39,45,47,59,63,65,
                            69,75,77,83,87,89,93,95,105], "full n106 history")
    require(tau106[2] == 0 and tau106[7] == 1 and
            tau106[13] == 93 and tau106[11] == 95, "n106 exact owners")
    require(graph(106,tau106,5,1,4) == {(11,2):{7},(13,1):{7}},
            "n106 complete original graph")
    require((15-tau106[7])//7 == 2 and (29-tau106[7])//7 == 4,
            "n106 both periods exceed cutoff one")
    # A repeated entry is a repeated ticket, not a new label or owner.
    require(Fraction(61*2,5) > 8*((13).bit_length()-1), "duplicate-ticket falsifier")
    require(cascades > 0, "genuine histories exhibit deletion cascades")
    print(f"PASS: 499 full endpoints; {cases} peelings; {inputs} input rows; "
          f"{labels} processed labels; {removed} removed rows; "
          f"{retained} retained rows; {cascades} cascades; {cuts} cuts")
    print("Chronology, complete neighborhoods, co-owners, zero degree and empty graphs passed.")
    print("Least fixed-(J,Z,R,K)=(4,5,1,1) long-period corridor failure: n106; full scan passed.")
    print("Finite Legal graphs only; no #170 supply or full Erdős #460 conclusion.")

if __name__ == "__main__":
    main()
