"""Exact controls for the two-endpoint prime band. Python 3.9+."""
from fractions import Fraction
from math import prod, isqrt


def primes(limit):
    return [p for p in range(2, limit + 1)
            if all(p % q for q in range(2, isqrt(p) + 1))]


def check(d, n, m):
    ps = primes(2*d)
    band = [p for p in ps if p > d]
    assert d >= 2 and band and min(n, m) > 2*d
    for p in ps:
        assert (n + m) % p == 0
        assert (n % p == 0) == (p <= d)
        assert (m % p == 0) == (p <= d)
    owners = set()
    sides = []
    for x in (n, m):
        good = []
        for p in band:
            q = next((q for q in ps if q <= p and (x-p) % q == 0), None)
            if q is None:
                good.append(p)
            else:
                assert d < q < p and q not in owners
                owners.add(q)
        sides.append(good)
    mass = lambda s: sum(Fraction(1, p) for p in s)
    surplus = sum(map(mass, sides)) - mass(band) - Fraction(1, band[0])
    assert surplus >= 0
    return sides, surplus


if __name__ == "__main__":
    assert check(10, 90510, 9609180) == ([[11], [11, 13, 17, 19]], 0)
    count = 0
    for d in range(2, 101):
        w = prod(primes(d))
        t = prod(primes(2*d))
        for k in range(1, 101):
            n = k*w
            if n <= 2*d or any(n % p == 0 for p in primes(2*d) if p > d):
                continue
            m = (n // t + 2)*t - n
            check(d, n, m)
            count += 1
    print(count, "paired cases passed, including separate equality control at D=10")
