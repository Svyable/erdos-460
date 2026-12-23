"""Finite control for simultaneous, forced owners and a broken CRT seam."""
from math import gcd


def scan(n, limit):
    owners = []
    rejected = {}
    for a in range(limit + 1):
        earlier = [b for b in owners if gcd(n - a, n - b) > 1]
        if earlier:
            rejected[a] = earlier
        else:
            owners.append(a)
    return owners, rejected


def endpoint(primes, broken):
    n, period = 0, 1
    for p in primes:
        r = 1 if p == 2 else (2 if p <= 7 else 10)
        if broken and p == 3:
            r = 0
        n += period * ((r - n) * pow(period, -1, p) % p)
        period *= p
    return n + period


def check():
    primes = [p for p in range(2, 55)
              if all(p % t for t in range(2, p))]
    n = endpoint(primes, False)
    owners, rejected = scan(n, 54)
    for b, a, p in [(2, 8, 3), (10, 54, 11)]:
        labels = [q for q in primes if q <= a and (n - a) % q == 0]
        if not (a*a < n and a < p*p and labels == [p] and b in owners
                and rejected.get(a) == [b]):
            raise ValueError((n, b, a, labels, rejected.get(a)))
    broken = endpoint(primes, True)
    if 8 not in scan(broken, 54)[0]:
        raise ValueError("changing the old residue should free offset 8")
    print("Two sole blockers verified at", n, "and the broken residue frees 8")


if __name__ == "__main__":
    check()
