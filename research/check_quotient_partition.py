"""Independent checks for QuotientPartition.lean. Standard library only."""
from fractions import Fraction
from math import ceil


def tables(limit):
    least = list(range(limit + 1))
    largest = [1] * (limit + 1)
    for p in range(2, limit + 1):
        if least[p] == p:
            for i in range(p, limit + 1, p):
                least[i] = min(p, least[i])
                largest[i] = p
    least[1] = limit + 1
    return least, largest


def verify(limit):
    least, largest = tables(limit)
    total = Fraction(0)
    rough = [[] for _ in range(limit + 1)]
    peak = Fraction(0)
    count = 0
    for n in range(1, limit + 1):
        if n > 1:
            total += Fraction(1, n-1)
        rough[n] = [u for u in range(1, n) if least[u] > n-u]
        expected = sum(Fraction(1, n-u) for u in rough[n])
        threshold = ceil(total) + 1
        debit = upper = Fraction(0)
        seen = set(rough[n])
        for d in range(2, n//2 + 1):
            q = n//d
            for u in rough[q]:
                if largest[d] > least[u]:
                    continue
                m = d*u
                assert 1 <= m < n and m not in seen
                seen.add(m)
                j = q-u
                assert n-m == d*j + n%d
                debit += Fraction(1, n-m)
                upper += Fraction(1, d*j if j >= threshold else n-m)
        assert len(seen) == n-1
        assert total == expected + debit
        assert 0 <= upper-debit <= 1
        count += n-1
        peak = max(peak, upper-debit)
    print(limit, "endpoints,", count, "terms, max observed rounding error", float(peak))


if __name__ == "__main__":
    verify(600)
