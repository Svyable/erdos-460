"""Independent exact gcd replay for FirstHitTriangle.lean.
No Lean source is read by this checker. Python -O keeps every test.
"""
from functools import lru_cache
from math import gcd, isqrt


def need(cond, *data):
    if not cond:
        raise AssertionError(data)


@lru_cache(maxsize=None)
def factors(m):
    need(m >= 1, "bad mark", m)
    out = []
    d = 2
    while d * d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        out.append(m)
    return tuple(out)


def primes_lt(n):
    return [p for p in range(2, n) if factors(p) == (p,)]


def replay(n):
    chosen = [0]                  # genuine anchor, not a chargeable offset
    owner = {p: 0 for p in factors(n)}
    for d in range(1, n):
        mark_primes = factors(n - d)
        direct = all(gcd(n - d, n - b) == 1 for b in chosen)
        ledger = all(p not in owner for p in mark_primes)
        need(direct == ledger, "scan mismatch", n, d)
        if direct:
            chosen.append(d)
            for p in mark_primes:
                owner[p] = d
    from collections import defaultdict
    fibres = defaultdict(list)
    for p, b in owner.items():
        fibres[b].append(p)
    for b, ps_at_b in fibres.items():
        for i, p in enumerate(ps_at_b):
            for q in ps_at_b[i+1:]:
                need(p*q <= n-b, "co-owned prime product", n, b, p, q)
    delays = 0
    ps = primes_lt(n)
    for i, p in enumerate(ps):
        need(p in owner, "missing prime acquisition", n, p)
        if n % p == 0:
            need(owner[p] == 0, "anchor owner", n, p)
            continue
        r = n % p
        need(r > 0 and r < p and r < n, "first residue", n, p, r)
        need(owner[p] >= r, "premature owner", n, p, r, owner[p])
        eligible = [
            q for q in ps[:i]
            if owner[q] < r and (r - owner[q]) % q == 0
        ]
        eligible_direct = [
            q for q in ps[:i]
            if (n-r) % q == 0 and owner[q] < r
        ]
        need(eligible == eligible_direct, "shadow/mark mismatch", n, p, r)
        need((owner[p] == r) == (not eligible),
             "first-hit equivalence", n, p, r, owner[p], eligible)
        if owner[p] != r:
            delays += 1
            need(eligible and owner[p] > r, "delay missing culprit", n, p, r)
            need(all(q <= r-owner[q] for q in eligible),
                 "small-prime gap", n, p, r)
        if n < 2*p:
            need(owner[p] == n-p and (n-p) in chosen,
                 "large prime exact owner", n, p, owner[p])
    # Independent exact integer-scaled cost bridge for all selected first hits
    # from primes whose pairwise products exceed n.
    hits = [(p, n % p) for p in ps if p > isqrt(n) and
            n % p and owner[p] == n % p]
    need(len(set(r for p, r in hits)) == len(hits), "large hit injectivity", n)
    need(all(r in chosen for p, r in hits), "large hit not selected", n)
    for K in (n, 2*n+1):
        lower = sum(K // r for p, r in hits)
        upper = sum(K // d for d in chosen[1:])
        need(lower <= upper, "scaled cost lower bound", n, K, lower, upper)
    return len(chosen)-1, delays


if __name__ == "__main__":
    total = [0, 0]
    for n in list(range(3, 1001)) + [1009, 1013, 1155, 1386, 1820, 2310, 30030]:
        rows = replay(n)
        total = [a+b for a,b in zip(total, rows)]
    for n,p,r,owner_p,q,owner_q in [(8,3,2,5,2,0),
                                   (13,5,3,8,2,1)]:
        chosen = [0]
        tau = {p0: 0 for p0 in factors(n)}
        for d in range(1, n):
            f = factors(n-d)
            if all(gcd(n-d, n-b) == 1 for b in chosen):
                chosen.append(d)
                for p0 in f: tau[p0] = d
        need(tau[p] == owner_p and tau[q] == owner_q
             and q < p and (r-tau[q]) % q == 0,
             "control", n, p, r, tau)
    print("FirstHitTriangle PASS: endpoints 3..1000 + 7 larger;"
          " selected positives =", total[0], " delayed first hits =", total[1])
    print("Sharp controls: (n,p,r,tau(p),q,tau(q))"
          " = (8,3,2,5,2,0), (13,5,3,8,2,1)")
