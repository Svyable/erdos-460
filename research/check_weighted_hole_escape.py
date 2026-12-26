#!/usr/bin/env python3
"""Independent finite replay of the weighted-hole source decomposition.

A direct prime-factor greedy oracle, no Lean evaluator, solver or floating
point arithmetic. Explicit checks remain active under python -O.
"""
from fractions import Fraction

N = 6000
factors = [[] for _ in range(N + 1)]
for p in range(2, N + 1):
    if not factors[p]:
        for m in range(p, N + 1, p):
            factors[m].append(p)
primes = [p for p in range(2, N + 1) if factors[p] == [p]]
primes = [p for p in primes if p in factors[p]]  # prime is its own factor


def require(test, data):
    if not test:
        raise RuntimeError(data)


def mass(values):
    return sum((Fraction(1, p) for p in values), Fraction(0))


def prefix(n, D):
    owners = {p: 0 for p in factors[n]}
    selected = set()
    for a in range(1, D + 1):
        fs = factors[n-a]
        if not any(p in owners for p in fs):
            selected.add(a)
            for p in fs:
                owners[p] = a
    return selected, owners


count = good_cases = bad_cases = mixed = owner_checks = 0
controls = {}
for n in range(20, N + 1):
    D = min(n-1, 200)
    selected, owners = prefix(n, D)
    for s in range(2, min(8, D) + 1):
        if s in selected:
            continue
        present = set(factors[n-s])
        for L in (2, 3, 5, 7, 11):
            E0 = [q for q in primes if q <= L and q not in present]
            k = 1
            for q in E0:
                k *= q
            P = [p for p in present if p > max(s, k, L) and s+k*p <= D]
            if not P:
                continue
            count += 1
            used, good, bad, edges = set(), [], [], []
            for p in P:
                a = s+k*p
                badq = [q for q in factors[n-a] if q != p and q <= a]
                qf = [q for q in factors[n-a] if q > L and q <= a and q not in present]
                edges.extend((p, q) for q in qf)
                if badq:
                    require(all(q in qf for q in badq), ("late hole", n,s,L,p,badq))
                    bad.append(p)
                else:
                    good.append(p)
                    b = owners.get(p)
                    require(b is not None and s < b <= a and (b-s) % p == 0
                            and p <= b and b not in used,
                            ("actual proper owner", n,s,L,p,b))
                    used.add(b)
                    owner_checks += 1
            require(mass(good) <= (k+1)*mass(used), ("owner bill", n,s,L))
            require(mass(bad) <= mass(p for p, _ in edges), ("union bill", n,s,L))
            require(mass(P) == mass(good)+mass(bad), ("split", n,s,L))
            good_cases += bool(good)
            bad_cases += bool(bad)
            mixed += bool(good and bad)
            if (n,s,L) in ((44,2,2),(72,2,3)):
                controls[n,s,L] = (k, sorted(good), sorted(bad), sorted(used))

require((count, good_cases, bad_cases, mixed, owner_checks)
        == (40227,19696,27805,7274,23154),
        (count,good_cases,bad_cases,mixed,owner_checks))
require(controls[(44,2,2)] == (1,[3],[7],[5]), controls)
require(controls[(72,2,3)] == (3,[7],[5],[23]), controls)
print("PASS", count, "nonempty source packets;", good_cases, "good;",
      bad_cases, "bad;", mixed, "mixed;", owner_checks, "owner checks")
