"""Independent gcd/prime-packing tests; explicit checks survive python -O."""
from fractions import Fraction
from itertools import product
from math import gcd

def need(ok, label):
    if not ok:
        raise RuntimeError(label)

def prime_factors(k):
    out = []
    p = 2
    while p*p <= k:
        if k % p == 0:
            out.append(p)
            while k % p == 0:
                k //= p
        p += 1
    if k > 1:
        out.append(k)
    return out

def greedy(n, D):
    S = []
    for a in range(D):
        if all(gcd(n-a, n-b) == 1 for b in S):
            S.append(a)
    return S

def packing(n, D, scale, x):
    loads = {}
    for a in range(D):
        for p in prime_factors(n-a):
            loads[p] = loads.get(p, 0) + x[a]
    return all(z <= scale for z in loads.values())

def coverage(n, D, scale, x, chronological=True):
    for a in range(D):
        rows = range(a) if chronological else range(D)
        prior = sum(x[b] for b in rows if b != a and gcd(n-a, n-b) > 1)
        if x[a] + prior < scale:
            return False
    return True

def feasible(n, D, scale, x):
    return 0 <= D <= n and packing(n,D,scale,x) and coverage(n,D,scale,x)

count = feasible_count = unit_slack_count = 0
for n in range(9):
    for D in range(n+1):
        S = set(greedy(n,D))
        for scale in (0,1,2):
            canonical = tuple(scale if a in S else 0 for a in range(D))
            need(feasible(n,D,scale,canonical), ("canonical",n,D,scale))
            for x in product(range(scale+1), repeat=D):
                count += 1
                if feasible(n,D,scale,x):
                    feasible_count += 1
                    need(x == canonical, ("capped rigidity",n,D,scale,x,canonical))
        if n <= 6:
            for scale in (0,1,2):
                for x in product(range(scale+3), repeat=D):
                    count += 1
                    expected = all(
                        x[a] >= scale if n-a == 1
                        else x[a] == (scale if a in S else 0)
                        for a in range(D))
                    got = feasible(n,D,scale,x)
                    need(got == expected, ("unit classification",n,D,scale,x,expected,got))
                    if got:
                        feasible_count += 1
                        unit_slack_count += int(D == n and D > 0 and x[-1] > scale)

perturbations = 0
for n in range(2,101):
    for D in sorted({1,n//2,n-1,n}):
        S = set(greedy(n,D))
        scale = 3
        canonical = [scale if a in S else 0 for a in range(D)]
        need(feasible(n,D,scale,canonical), ("larger canonical",n,D))
        for a in range(D):
            x = canonical.copy()
            if a in S:
                x[a] -= 1
                need(not coverage(n,D,scale,x), ("lost chronological demand",n,D,a))
            else:
                x[a] += 1
                need(not packing(n,D,scale,x), ("packing conflict",n,D,a))
            perturbations += 1
        if D == n:
            x = canonical.copy()
            x[n-1] += 17
            need(feasible(n,D,scale,x), ("unit slack",n))
            for cost in (
                    [0 if a == 0 else 1 for a in range(D)],
                    [a*a for a in range(D)],
                    [Fraction(0) if a == 0 else Fraction(1,a) for a in range(D)]):
                need(sum(cost[a]*canonical[a] for a in range(D)) <=
                     sum(cost[a]*x[a] for a in range(D)), ("cost",n))

x = (1,1,1,1)
need(coverage(4,4,1,x), "packing-deletion positive control")
need(not packing(4,4,1,x), "packing-deletion negative control")
need(2 not in greedy(4,4), "genuine rejected coordinate")

n = 14
alternate = {0,1,3,9,11,13}
x = [int(a in alternate) for a in range(n)]
need(packing(n,n,1,x), "unordered packing")
need(coverage(n,n,1,x,chronological=False), "unordered domination")
need(not coverage(n,n,1,x), "chronology deletion")
need(sum(x[b] for b in range(5) if gcd(n-5,n-b)>1) + x[5] == 0,
     "specific missing chronological row")
actual = set(greedy(n,n))
need(actual == {0,1,3,5,9,13}, "actual n=14")
actual_cost = sum((Fraction(1,a) for a in actual if a), Fraction())
alternate_cost = sum((Fraction(1,a) for a in alternate if a), Fraction())
need(actual_cost - alternate_cost == Fraction(6,55), "strict cheaper relaxation")

print(f"PASS: {count} finite vectors; {feasible_count} feasible; "
      f"{unit_slack_count} excess-unit vectors; {perturbations} perturbations")
print("PASS: packing-deletion n=4; chronology-deletion n=14; gap=6/55; "
      "zero scale, empty prefixes, full unit, exact rational costs")
