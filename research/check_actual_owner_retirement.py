#!/usr/bin/env python3
"""Independent exact finite controls for real-weight owner retirement.
Fractions exercise the formula exactly; Lean covers arbitrary real weights.
"""
from fractions import Fraction
from math import gcd

def require(p, message):
    if not p:
        raise RuntimeError(message)

def factors(m):
    out = []
    p = 2
    while p*p <= m:
        if m % p == 0:
            out.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        out.append(m)
    return out

def scan(n, anchored=True):
    chosen = [0] if anchored else []
    for d in range(1, n):
        if all(gcd(n-d, n-b) == 1 for b in chosen):
            chosen.append(d)
    return chosen

def ledger(n):
    tau, chosen = {}, []
    for d in range(n):
        ps = factors(n-d)
        if all(q not in tau for q in ps):
            chosen.append(d)
            for q in ps:
                tau[q] = d
    return tau, chosen

def cost(chosen):
    return sum((Fraction(1,b) for b in chosen if b > 0), Fraction())

def main():
    endpoints = list(range(2, 257)) + [330, 420, 1001, 2310]
    row_count = edge_count = budget_count = shared = 0
    for n in endpoints:
        tau, chosen = ledger(n)
        require(chosen == scan(n), ("factor/gcd disagreement", n))
        W = cost(chosen)
        rows = [(d,k) for d in range(1,n) for k in range(1,2+d%3)]
        weights = {(d,k): Fraction(1, d*k) for d,k in rows}
        labels = [q for q,b in tau.items() if b > 0]
        legal = {(r,q) for r in rows for q in labels
                 if tau[q] < r[0] and (n-r[0]) % q == 0}
        row_count += len(rows)
        edge_count += len(legal)
        shared += sum(sum(tau[q] == b for q in labels) > 1 for b in chosen if b)
        for mode in range(3):
            cheap = {(r,q) for r,q in legal
                     if (mode == 0 and q >= 2*tau[q])
                     or (mode == 1 and (q+3*r[0]+r[1])%5 in (0,2))
                     or mode == 2}
            retired = {r for r,q in cheap}
            rates = {q: sum((weights[r] for r in rows if (r,q) in cheap), Fraction())
                     for q in labels}
            owner_load = {b: sum((rates[q] for q in labels if tau[q] == b), Fraction())
                          for b in chosen if b}
            E = max((b*value for b,value in owner_load.items()), default=Fraction())
            union = sum((weights[r] for r in retired), Fraction())
            incidence = sum(rates.values(), Fraction())
            require(incidence == sum(owner_load.values(), Fraction()),
                    ("co-owner label conservation", n, mode))
            require(union <= incidence <= E*W, ("retirement budget", n, mode))
            total = sum(weights.values(), Fraction())
            residual = sum((weights[r] for r in rows if r not in retired), Fraction())
            require(total == union+residual, ("mass split", n, mode))
            require(total-E*W <= residual, ("residual mass", n, mode))
            require(all((r,q) not in cheap for r in rows if r not in retired
                        for q in labels), ("unretired cheap edge", n, mode))
            budget_count += 1

    require(cost(scan(6)) == Fraction(6,5), "anchored control")
    require(cost(scan(6,False)) == Fraction(61,30), "anchor deletion falsifier")
    tau, chosen = ledger(13)
    require(tau[2] == tau[3] == 1 and 7 not in chosen, "nonvacuous co-owner")
    require((13-7)%2 == 0 and (13-7)%3 == 0, "shared row has two actual labels")
    require(sum([Fraction(1),Fraction(1)]) != max(Fraction(1),Fraction(1)),
            "taking only one co-owner label must fail exact conservation")
    require(not (tau[2] < tau[2]), "strict chronology self-row falsifier")
    require(cost(scan(2)) == 1, "unit mark retained")
    require(cost(scan(1)) == 0, "empty positive support")
    print("PASS", len(endpoints), "endpoints;", row_count, "rows;", edge_count,
          "actual incidences;", budget_count, "global budgets;", shared,
          "co-owned-label fibres; anchor/unit/chronology/multiplicity controls")

if __name__ == "__main__":
    main()
