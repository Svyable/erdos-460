#!/usr/bin/env python3
"""Independent finite arithmetic and actual strict-greedy controls.

No finite scan is a test of an unbounded bounded-cost sequence.
All checks use explicit raises, including under python -O.
"""
import json
from math import gcd, prod

LIMIT = 800
SPF = [0] * (LIMIT + 1)
for p in range(2, LIMIT + 1):
    if not SPF[p]:
        for m in range(p, LIMIT + 1, p):
            if not SPF[m]:
                SPF[m] = p
PRIMES = [p for p in range(2, 44) if SPF[p] == p]


def require(ok, message, data=None):
    if not ok:
        raise RuntimeError((message, data))


def factors(m):
    result = []
    while m > 1:
        p = SPF[m]
        result.append(p)
        while m % p == 0:
            m //= p
    return result


def scan(n):
    selected, owners = [], [n] * (n + 1)
    for d in range(n):
        fs = factors(n - d)
        direct = all(gcd(n - d, n - b) == 1 for b in selected)
        reserved = all(owners[p] == n for p in fs)
        require(direct == reserved, 'gcd/reservation disagreement', (n, d))
        if direct:
            selected.append(d)
            for p in fs:
                owners[p] = d
    return selected, owners


def buckets(n, b, p, r, J):
    return [gcd(n - b, abs(n // p + J - 1 - n // r - c))
            for c in range(2 * J - 1)]


def controls():
    _, owner = scan(463)
    require([owner[q] for q in (2, 3, 7, 11, 13, 17)] ==
            [1, 1, 1, 1, 60, 174], '463 actual owner fixture')
    rows = [(2, 1, 1), (3, 2, 0), (7, 0, 6), (11, 2, 5)]
    gs = buckets(463, 1, 13, 17, 7)
    for q, j, k in rows:
        require(1 < 463 % 13 + j * 13 < owner[13], '463 left chronology')
        require(1 < 463 % 17 + k * 17 < owner[17], '463 right chronology')
        require((463 // 13 - j) % q == (463 // 17 - k) % q == 0,
                '463 cofactor incidence')
        require(gs[j + 6 - k] % q == 0, '463 relative bucket')
    require(prod(q for q, _, _ in rows) == 462 > 225, 'old envelope falsifier')
    require(prod(gs) == 5588352 and prod(gs) % 462 == 0, '463 mixed product')

    _, owner = scan(666)
    require(all(owner[q] == 1 for q in (5, 7, 19)), '666 actual owner')
    for q, j, k in ((5, 4, 2), (7, 4, 1), (19, 1, 3)):
        require(1 < 666 % 17 + j * 17 < owner[17], '666 left chronology')
        require(1 < 666 % 29 + k * 29 < owner[29], '666 right chronology')
    require(665 > 17 * 29 + 29 - 17, '666 old cap fails')
    require(prod(buckets(666, 1, 17, 29, 5)) == 23275, '666 new product')
    require(23275 % 665 == 0, '666 product incidence')
    gs666 = buckets(666, 1, 17, 29, 5)
    require(gs666[1] == gs666[6] == 5 and gcd(gs666[1], gs666[6]) == 6 - 1,
            'small-label overlapping buckets')
    require(5 < 2 * 5 - 1, 'large-label threshold deletion')

    # Without lateness, the small determinant can vanish.
    _, owner = scan(43)
    require(owner[2] == owner[3] == owner[7] == 1, '43 actual acquired targets')
    require(buckets(43, 1, 2, 3, 1) == [7], 'zero determinant')
    require(7 > 2 * 3 + 1 - 1, 'deleted lateness falsifier')
    # Nat subtraction at a nonpositive cofactor creates a spurious hit.
    require(max(43 // 11 - 4, 0) % 2 == 0 and (43 // 13 - 1) % 2 == 0,
            'zero cofactor premise')
    require(buckets(43, 1, 11, 13, 5)[7] % 2 != 0, 'zero cofactor falsifier')
    require(prod(buckets(43, 1, 11, 13, 2)) == 42 and 42 % (2 ** 6) != 0,
            'repeated-label falsifier')
    require(prod([]) == 1, 'empty product')


def main():
    controls()
    stats = dict(endpoints=0, buckets=0, actual_families=0, actual_labels=0,
                 multi_label_families=0, unequal_profiles=0, low_label_families=0)
    partition = dict(bucket_pair_checks=0, canonical_labels=0)
    for n in range(2, LIMIT + 1):
        selected, owners = scan(n)
        stats['endpoints'] += 1
        for b in selected:
            if b == 0 or n - b <= 1:
                continue
            own = factors(n - b)
            for i, p in enumerate(PRIMES):
                if p > n or owners[p] <= b:
                    continue
                for r in PRIMES[i + 1:]:
                    if r > n:
                        continue
                    tp, tr, a, z = n // p, n // r, n % p, n % r
                    for J in (1, 2, 3, 5, 7):
                        gs = buckets(n, b, p, r, J)
                        M = p * r * J + b * (r - p)
                        require(all(g < M for g in gs), 'bucket cap', (n, b, p, r, J))
                        stats['buckets'] += len(gs)
                        rows = []
                        for q in own:
                            left = [j for j in range(tp % q, min(J, tp), q)
                                    if b < a + j * p < owners[p]]
                            right = [k for k in range(tr % q, min(J, tr), q)
                                     if b < z + k * r < owners[r]]
                            if left and right:
                                rows.append((q, left, right))
                        if not rows:
                            continue
                        stats['actual_families'] += 1
                        stats['actual_labels'] += len(rows)
                        stats['multi_label_families'] += len(rows) > 1
                        Q = prod(q for q, _, _ in rows)
                        if n <= 200 or n in (463, 666):
                            for c in range(len(gs)):
                                for d in range(c + 1, len(gs)):
                                    overlap = gcd(gs[c], gs[d])
                                    require((d - c) % overlap == 0 and overlap <= d - c,
                                            'bucket overlap divides index gap')
                                    partition['bucket_pair_checks'] += 1
                        for q, left, right in rows:
                            code = None
                            if q >= 2 * J - 1:
                                codes = [c for c, g in enumerate(gs) if g % q == 0]
                                require(len(codes) == 1, 'large label has unique bucket')
                                code = codes[0]
                                partition['canonical_labels'] += 1
                            for j in left:
                                for k in right:
                                    require(gs[j + J - 1 - k] % q == 0,
                                            'relative slot incidence', (n, b, p, r, q, j, k))
                                    if code is not None:
                                        require(code == j + J - 1 - k,
                                                'canonical bucket independent of witnesses')
                                    stats['unequal_profiles'] += j != k
                        require(prod(gs) % Q == 0, 'mixed product divisibility')
                        require(Q <= (M - 1) ** (2 * J - 1), 'mixed product cap')
                        if all(J < q < p for q, _, _ in rows) and r < 2 * p:
                            stats['low_label_families'] += 1
    expected = dict(endpoints=799, buckets=19453306, actual_families=82948,
                    actual_labels=98274, multi_label_families=13803,
                    unequal_profiles=145691, low_label_families=11711)
    require(stats == expected, 'independent JavaScript/Python counts', stats)
    require(all(v > 0 for v in partition.values()), 'partition checks are nonvacuous')
    print('PASS ' + json.dumps(stats, sort_keys=True))
    print('PASS ' + json.dumps(partition, sort_keys=True))


if __name__ == '__main__':
    main()
