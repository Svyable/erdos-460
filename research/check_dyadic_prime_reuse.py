"""Exact rational controls for a cap per prime and target dyadic bucket.

Genuine anchored greedy histories are computed directly by gcd.  Synthetic
geometric controls are labeled separately and never called greedy histories.
"""
from collections import defaultdict
from fractions import Fraction
from math import gcd, isqrt


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def bits(n):
    return n.bit_length() - 1


def direct_history(n):
    selected = [0]
    for a in range(1, n):
        if all(gcd(n - a, n - b) == 1 for b in selected):
            selected.append(a)
    return selected


def primes_to(n):
    return [p for p in range(2, n + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def incidence_rows(n, primes, R, J):
    selected = direct_history(n)
    owner = {q: b for b in selected for q in primes
             if q <= n - b and (n - b) % q == 0}
    rows = []
    for p in primes:
        if p > n:
            break
        for j in range(min(J, n // p)):
            a = n % p + j * p
            if not 0 < a < owner.get(p, n):
                continue
            cofactor = n // p - j
            legal = [q for q in primes if q > max(R, J)
                     and R * q < p and cofactor % q == 0
                     and 0 < owner.get(q, n) < a]
            if legal:
                q = legal[0]
                require((a - owner[q]) % q == 0, 'same-endpoint owner progression')
                rows.append((p, j, q, owner[q]))
    return rows


def verify_bound(rows, n, R, K):
    groups = defaultdict(list)
    for p, j, q, b in rows:
        groups[q, bits(p)].append((p, j, q, b))
    require(all(len(group) <= K for group in groups.values()), 'per-bucket cap')
    value = sum((Fraction(bits(p), p) for p, _, _, _ in rows), Fraction())
    require(R * value <= 32 * K * bits(n), 'dyadic prime bound')
    return value


def main():
    primes = primes_to(350)
    windows = incidences = layers = low_mass_checks = heavy_fibers = 0
    nonempty_R_gt_one = False
    for n in range(2, 351):
        for R, J in ((1, 1), (1, 2), (2, 2), (3, 3)):
            rows = incidence_rows(n, primes, R, J)
            windows += 1
            incidences += len(rows)
            nonempty_R_gt_one |= bool(rows) and R > 1
            groups = defaultdict(list)
            for row in rows:
                p, _, q, _ = row
                groups[q, bits(p)].append(row)
            for K in (1, 2, 4):
                # At most K strongest tickets in EVERY bucket, even when a
                # prime and its owner occur in several buckets.
                chosen = [row for group in groups.values()
                          for row in sorted(group, key=lambda r: Fraction(bits(r[0]), r[0]),
                                            reverse=True)[:K]]
                verify_bound(chosen, n, R, K)
                layers += bool(chosen)
                low = [row for group in groups.values() if len(group) <= K for row in group]
                low_mass = verify_bound(low, n, R, K)
                total = sum((Fraction(bits(p), p) for p, _, _, _ in rows), Fraction())
                high = total - low_mass
                require(total - Fraction(32 * K * bits(n), R) <= high,
                        'same-endpoint heavy remainder')
                for group in groups.values():
                    if len(group) > K:
                        require(len({row[0] for row in group}) == len(group),
                                'distinct targets in one bucket')
                        heavy_fibers += 1
                low_mass_checks += 1
    require(incidences and layers and heavy_fibers and nonempty_R_gt_one,
            'nonvacuous actual-history coverage')

    # Genuine repeated prime in different target buckets: neither a distinct
    # owner nor a globally distinct prime hypothesis holds here.
    cross_bucket = [(7, 0, 2, 1), (11, 0, 2, 1)]
    actual = incidence_rows(31, primes, 1, 1)
    require(all(row in actual for row in cross_bucket), 'n31 genuine fixture')
    require(len({q for _, _, q, _ in cross_bucket}) == 1, 'same actual label')
    require(len({bits(p) for p, _, _, _ in cross_bucket}) == 2, 'different buckets')
    verify_bound(cross_bucket, 31, 1, 1)

    # Same bucket, two actual distinct targets: K=1 must classify it heavy.
    repeated_bucket = [(11, 0, 2, 1), (13, 0, 2, 1)]
    actual = incidence_rows(29, primes, 1, 1)
    require(all(row in actual for row in repeated_bucket), 'n29 genuine fixture')
    require(len({(q, bits(p)) for p, _, q, _ in repeated_bucket}) == 1,
            'same-bucket positive control')
    verify_bound(repeated_bucket, 29, 1, 2)

    # Dropping the cap is false, even by copying one genuine legal ticket.
    # This is a repeated-ticket falsifier, not 241 distinct genuine rows.
    require((5, 0, 2, 1) in incidence_rows(13, primes, 1, 1), 'n13 ticket')
    require(241 * Fraction(2, 5) > 32 * bits(13), 'cap-deletion falsifier')

    # Synthetic exact geometric family: 59 target buckets of one prime.
    # The arithmetic inequality does not require a greedy interpretation.
    synthetic = [(2 ** j + i, i, 2, 1) for j in range(2, 61) for i in range(3)]
    verify_bound(synthetic, 2 ** 61, 1, 3)
    verify_bound([], 1, 1, 0)
    print('PASS actual histories:', windows, 'windows;', incidences, 'assigned rows;',
          layers, 'nonempty truncated families;', low_mass_checks, 'remainder checks;',
          heavy_fibers, 'heavy same-block fibers')
    print('PASS n31 cross-block reuse, n29 same-block targets, repeated-ticket falsifier')
    print('PASS separately labeled synthetic 59-bucket family and empty boundary')


if __name__ == '__main__':
    main()
