"""Exact prefix controls for mixed row/prime fractional cover.

No asymptotic inference. Full S is never replaced by a prefix in a
counterexample claim. A certified prefix lower bound is compared only
with the same endpoint's actual strict prefix.
"""
from fractions import Fraction as Q
from math import gcd, isqrt
from replay import candidate_factors, deadlines, force, gcd_scan, mass, prune, require, scan_from_factors


def analyze(n):
    H = isqrt(n-1)
    F = candidate_factors(n, H)
    U0 = set(F)
    D = deadlines(F, U0)
    U1 = prune(F, U0, D)
    P = force(F, U1)
    G, _ = scan_from_factors(F)
    require(G == gcd_scan(n, H), ("gcd/factor", n))
    require(P <= G <= U1, ("envelope", n))
    rows = {d: {a for a in U1 if a <= d and
                (a == d or gcd(n-d, n-a) > 1)} for d in U0}
    primes = {p: {a for a in U1 if a <= d and (n-a) % p == 0}
              for p, d in D.items()}
    require(all(B & G for B in rows.values()), ("row cover", n))
    require(all(B & G for B in primes.values()), ("prime cover", n))
    return H, D, U1, P, G, rows, primes


def valid(U, P, charges):
    return (all(w >= 0 and B for B, w in charges) and
            all(sum((w for B, w in charges if a in B), Q(0)) <=
                (Q(0) if a in P else Q(1, a)) for a in U))


def best_disjoint(tickets, used=frozenset()):
    if not tickets:
        return Q(0)
    (B, w), *rest = tickets
    ans = best_disjoint(rest, used)
    if not B & used:
        ans = max(ans, w + best_disjoint(rest, used | B))
    return ans


def main():
    count = 0
    for n in range(2, 4501):
        H,D,U,P,G,R,B = analyze(n)
        count += len(R)
        # A deterministic fractional dual: insert each row up to its
        # minimum unused offset capacity. Baseline rows have zero capacity.
        cap = {a: Q(0) if a in P else Q(1,a) for a in U}
        charges = []
        for d, support in sorted(R.items()):
            w = min(cap[a] for a in support)
            if w:
                charges.append((support,w))
                for a in support:
                    cap[a] -= w
        require(valid(U,P,charges), ("capacity", n))
        require(mass(P)+sum((w for _,w in charges),Q(0)) <= mass(G),
                ("fractional mass",n))

    n = 21409
    H,D,U,P,G,R,B = analyze(n)
    require(H == 146 and G-P == {38,50}, "actual residual")
    require(R[38] == {24,38} and R[50] == {24,50}, "complete row supports")
    old = [(p,D[p],B[p]) for p in D if not B[p]&P]
    require(sorted((p,d,sorted(s)) for p,d,s in old) ==
            [(7,38,[24,38]),(13,128,[24,50,102,128])], "all residual earliest prime supports")
    # A later clean deadline for the same prime only enlarges its
    # support and lowers credit; earliest deadlines suffice for optimum.
    oldbest = best_disjoint([(s,Q(1,d)) for p,d,s in old])
    require(oldbest == Q(1,38), "old maximum")
    charges = [(R[38],Q(1,38)),(R[50],Q(7,456))]
    credit = sum((w for _,w in charges),Q(0))
    require(valid(U,P,charges) and credit == Q(1,24) > oldbest, "strict gain")
    require(not valid(U,P,[(R[38],Q(1,38)),(R[50],Q(1,50))]), "shared cap falsifier")
    require(mass(P)+credit <= mass(G), "same strict prefix")
    # Unit self-hit, repeated owner, and anchor boundary controls.
    require(gcd_scan(3,2) == {1,2}, "unit selected")
    require(not valid({1,2},set(),[({1},Q(1)),({1},Q(1))]), "duplicate overcharge")
    require(not valid({1,2},{1},[({1},Q(1,2))]), "baseline overlap")
    print("strict prefixes",4500)
    print("causal row obligations",count+len(R))
    print("n=21409 old optimum",oldbest,"new credit",credit,"strict gain",credit-oldbest)
    print("n=21409 baseline",mass(P),"actual residual",mass(G-P))
    print("PASS: mixed support cover, reciprocal capacity, overlap controls")


if __name__ == "__main__":
    main()
