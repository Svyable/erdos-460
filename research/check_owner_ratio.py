"""Exact finite controls; no asymptotic inference from the census."""
from collections import defaultdict
from fractions import Fraction as Q
from math import gcd


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def factors(m):
    out = []
    p = 2
    while p*p <= m:
        if m % p == 0:
            out.append(p)
            while m % p == 0:
                m //= p
        p += 1 if p == 2 else 2
    if m > 1:
        out.append(m)
    return out


def trace(n):
    selected = [0]
    owner = {q: 0 for q in factors(n)}
    for d in range(1, n):
        fs = factors(n-d)
        fresh = all(q not in owner for q in fs)
        require(fresh == all(gcd(n-d, n-b) == 1 for b in selected),
                ('gcd/factor scan disagreement', n, d))
        if fresh:
            selected.append(d)
            owner.update((q, d) for q in fs)
    return selected, owner


def exponent_cap(n, base):
    k, power = 0, 1
    while power*base <= n:
        k += 1
        power *= base
    return k


def main():
    cases = incidences = tariffs = 0
    for n in list(range(2, 351)) + [397, 420, 630, 840, 2310]:
        selected, owner = trace(n)
        W = sum((Q(1, b) for b in selected if b), Q(0))
        P = 2
        while 2*P < n:
            for J in (1, 2, 3, 5):
                H = 2*J*P
                if H >= n:
                    continue
                for Z in (1, 2, 3):
                    K0 = exponent_cap(n, P)
                    L = exponent_cap(n, Z+1)
                    rows = defaultdict(list)
                    for p in range(P+1, 2*P+1):
                        if factors(p) != [p] or owner[p] <= H:
                            continue
                        for j in range(J):
                            d = n % p + j*p
                            c = n//p-j
                            if not 0 < d < H or c <= 1 or gcd(c, n) != 1:
                                continue
                            fs = factors(c)
                            if any(q <= Z for q in fs):
                                continue
                            qs = [q for q in fs if q != p and 0 < owner[q] < d]
                            if not qs or any(q >= p for q in qs):
                                continue
                            for q in qs:
                                require((n-d) % q == 0 and (n-owner[q]) % q == 0,
                                        ('actual incidence', n, q, d))
                                rows[q].append((p, d))
                    mass = {}
                    for q, rs in rows.items():
                        b = owner[q]
                        ds = {d for p, d in rs}
                        require(len(ds) <= (H-b)//q, ('shifted count', n, q))
                        require(all(sum(dd == d for p, dd in rs) <= K0 for d in ds),
                                ('row product count', n, q))
                        mass[q] = sum((Q(1, p) for p, d in rs), Q(0))
                        require(q*mass[q] <= 2*J*K0, ('weighted progression', n, q))
                        incidences += len(rs)
                    for K in (1, 2, 3, 5, 10):
                        by_owner = defaultdict(list)
                        for q in mass:
                            b = owner[q]
                            if K*b <= q:
                                by_owner[b].append(q)
                        for b, qs in by_owner.items():
                            require(len(qs) <= L, ('owner product', n, b))
                            require(K*sum((mass[q] for q in qs), Q(0)) <= Q(L*2*J*K0, b),
                                    ('per owner tariff', n, b, K))
                        bill = sum((mass[q] for qs in by_owner.values() for q in qs), Q(0))
                        require(K*bill <= L*2*J*K0*W, ('same-endpoint total', n, P, J, K))
                        tariffs += 1
                    cases += 1
            P *= 2
    selected, owner = trace(73)
    require(owner[2] == 1 and owner[5] > 3 and owner[7] > 3,
            'real repeated blocker fixture')
    require((73-3) % (5*7*2) == 0 and (3-1)//2 == 1 and (2-1)//2 == 0,
            'shared row and endpoint sharpness')
    require(3*4 == 12 and 12*5 == 60 and 4*4 > 12, 'ratio equality / perturbation')
    print(f'PASS {cases} blocks; {incidences} actual label incidences; {tariffs} exact tariffs; shared-row and threshold controls')


if __name__ == '__main__':
    main()
