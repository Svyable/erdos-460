"""Exact rational regression for the elementary owner-rounding bridge."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt
import json


def primes_upto(n):
    return [p for p in range(2, n+1)
            if all(p % d for d in range(2, isqrt(p)+1))]


def verify_triangle(n, values, factors, dual, expected_gap):
    w = {m: Q(1, n-m) for m in values}
    assert all(gcd(a,b) > 1 for a,b in combinations(values, 2))
    assert all(sum(dual[p] for p in factors[m]) == w[m] for m in values)
    assert all(v >= 0 for v in dual.values())
    assert all(sum(Q(1,2) for m in values if p in factors[m]) <= 1 for p in dual)
    fractional = sum(w.values())/2
    assert fractional == sum(dual.values())
    integral = max(w.values())
    assert fractional-integral == expected_gap
    return fractional, integral


def check():
    primes = primes_upto(250)
    semis = [(p*q,p,q) for i,p in enumerate(primes)
             for q in primes[i+1:] if p*q < 250]
    checks = 0
    for n in range(2,251):
        for sparse in (False, True):
            S = [(m,p,q) for m,p,q in semis if m<n and (not sparse or m%3)]
            degrees = Counter(t for _,p,q in S for t in (p,q))
            masses = {m: Q(1+m%5, 5*max(degrees[p], degrees[q])) for m,p,q in S}
            for r in degrees:
                assert sum(masses[m] for m,p,q in S if r in (p,q)) <= 1
            owners = {p for _,p,_ in S}
            assert all(p <= isqrt(n) for p in owners)
            for D in {0, isqrt(n)//2, isqrt(n)}:
                selected = {}
                for m,p,q in S:
                    if n-m <= D:
                        assert D <= q
                        assert all(q not in (r,s) for u,r,s in S
                                   if u != m and n-u <= D)
                        selected[p] = max(selected.get(p,0), m)
                T = list(selected.values())
                assert all(gcd(a,b) == 1 for a,b in combinations(T,2))
                f = sum(Q(1,n-m)*masses[m] for m,_,_ in S)
                i = sum(Q(1,n-m) for m in T)
                assert f <= i + Q(len(owners),D+1), (n,D,S,T)
                checks += 1

    f30,i30 = verify_triangle(30, [6,10,15],
        {6:{2,3},10:{2,5},15:{3,5}},
        {2:Q(1,80),3:Q(7,240),5:Q(3,80)},Q(1,80))
    f202,i202 = verify_triangle(202,[189,192,196],
        {189:{3,7},192:{2,3},196:{2,7}},
        {2:Q(37,390),3:Q(1,195),7:Q(14,195)},Q(1,195))
    assert 13**2 <= 202 and all(202-13 <= m < 202 for m in (189,192,196))
    # The larger prime cannot serve as owner: two distinct larger owners can conflict.
    assert 6**2 <= 39 and all(39-6 <= m < 39 for m in (34,38))
    assert gcd(34,38) == 2 and 17 != 19
    print(json.dumps({"status":"PASS","rational_rounding_cases":checks,
        "N_max":250,"triangle_gap":str(f30-i30),
        "higher_power_short_window_gap":str(f202-i202),
        "wrong_owner_falsifier":[34,38],"empty_and_zero_width":True},sort_keys=True))


if __name__ == "__main__":
    check()
