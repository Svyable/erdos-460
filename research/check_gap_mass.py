"""Check the gap decomposition against direct least-prime factorization."""
from math import isqrt, lcm


def sieve(limit):
    factors = [[] for _ in range(limit + 1)]
    for p in range(2, limit + 1):
        if not factors[p]:
            for m in range(p, limit + 1, p):
                factors[m].append(p)
    return factors


def gate(m, p, primes):
    if m != p and p*p > m:
        return False
    for q in primes:
        if q >= p or q*q*p > m:
            break
        if m % q == 0:
            return False
    return True


def check():
    limit = 100000
    factors = sieve(limit)
    primes = [i for i in range(2, isqrt(limit)+1) if factors[i] == [i]]
    tests = 0
    for m in range(2, limit+1):
        for p in factors[m]:
            assert gate(m, p, primes) == (p == factors[m][0])
            tests += 1
    # Equality q^2 p = m must be tested.
    assert 3**2 * 5 == 45 and not gate(45, 5, primes)
    # The square test matters even with no qualifying small prime.
    assert not gate(15, 5, primes)
    count = 0
    for n in range(513):
        scale = lcm(*range(1, n))
        full = sum(scale//t for t in range(1,n))
        forced = sum(scale//(n-m) for m in range(1,n)
                     if not factors[m] or factors[m][0] > n-m)
        charged = []
        square = []
        for g in range(n):
            for p in factors[n-g]:
                m = n-g-p
                if m > 0 and gate(m,p,primes):
                    charged.append(g+p)
                    if p*p <= m:
                        square.append(g+p)
        assert len(charged) == len(set(charged))
        assert full == forced + sum(scale//t for t in charged)
        error = full - forced - sum(scale//t for t in square)
        assert 0 <= error <= 2*scale
        count += len(charged)
    print(tests, "prime divisor checks,", count, "charges across 513 endpoints")


if __name__ == "__main__":
    check()
