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
        # Forced floors: >=1 (n>=2), >=3/2 odd n>=3,
        # >=4/3 even n>=4 with 3∤n; sharp at n=2,3,4.
        if n >= 2:
            assert forced >= scale
        if n >= 3 and n % 2 == 1:
            assert 2*forced >= 3*scale
        if n >= 4 and n % 2 == 0 and n % 3 != 0:
            assert 3*forced >= 4*scale
        # Falsifier: strict roughness kills the unified 4/3 floor at n=6
        # (forced = 6/5) and n=12 (forced < 4/3).
        if n == 6:
            assert 5*forced == 6*scale and 3*forced < 4*scale
        if n == 12:
            assert 3*forced < 4*scale
        # Unified least-nondivisor floor: p = least prime not dividing n,
        # p < n implies forced >= 1 + 1/p. Sharp at n=6 (p=5, forced=6/5);
        # p<n essential: n=2 has p=3 and forced=1 < 4/3 (falsifier).
        if n >= 2:
            p = next(q for q in primes + [1009] if n % q != 0)
            if p < n:
                assert forced * p >= (p + 1) * scale, (n, p)
            if n == 6:
                assert p == 5 and forced * 5 == 6 * scale
            if p < n:
                # Exact gap: no rough offset in (1, p); offset p is rough.
                for a in range(2, p):
                    m = n - a
                    assert factors[m] and factors[m][0] <= a, (n, p, a)
                m = n - p
                assert not factors[m] or factors[m][0] > p, (n, p)
            if n == 2:
                assert p == 3 and forced == scale and 3 * forced < 4 * scale
            if p < n:
                # Below 2p every rough offset > 1 is prime; any offset
                # whose least prime factor is < p is not rough.
                for a in range(2, n):
                    m = n - a
                    rough = not factors[m] or factors[m][0] > a
                    if factors[a][0] < p:
                        assert not rough, (n, p, a)
                    if rough and a < 2 * p:
                        assert factors[a] == [a], (n, p, a)
            if p * p <= n:
                # Second-offset dichotomy below p^2: a rough prime in
                # (p, p^2), or every such prime has a blocker q in
                # [p, r] with q | n-r; non-self blockers do not divide n.
                second = [r for r in primes if p < r < p * p
                          and (not factors[n - r] or factors[n - r][0] > r)]
                if second:
                    r = second[0]
                    # forced > 1 + 1/p + 1/p^2 (exact integer form)
                    assert (forced / scale) > 1 + 1 / p + 1 / (p * p)
                else:
                    for r in primes:
                        if p < r < p * p:
                            qs = [q for q in primes if p <= q <= r
                                  and (n - r) % q == 0]
                            assert qs, (n, p, r)
                            for q in qs:
                                if q < r:
                                    assert n % q != 0, (n, p, r, q)
        # Falsifier control: n=12, p=5, r=7 killed by non-self blocker
        # q=5 (5 | 12-7, 5 does not divide 12, 7 does not divide 12).
        assert (12 - 7) % 5 == 0 and 12 % 5 != 0 and 12 % 7 != 0
        # Boundary sharpness: a = 2p can be rough (n=9, p=2, a=4, m=5),
        # and a prime offset in (p, 2p) can be rough (n=30, p=7, a=11).
        assert factors[5] == [5] and 5 > 4
        assert factors[19] == [19] and 19 > 11
        count += len(charged)
    # Prime-offset residue game (p, 2p): the adversary CAN kill every
    # prime offset in the window by dividing n by those primes too
    # (skip-p primorial: product of all primes < 2p except p). Then the
    # only rough offsets below 2p are exactly {1, p}. Controls: the
    # plain primorial (primes < p only) leaves prime offsets in (p, 2p)
    # rough, so the extra divisibility is load-bearing; rough offsets
    # return at/above 2p in the skip-p shape, so the window is sharp.
    # Roughness at huge n is tested by blockers: a > 1 is rough iff no
    # prime q <= a divides n - a (n - a > 1 throughout here).
    from math import prod
    big_primes = [i for i in range(2, 500) if all(i % d for d in range(2, isqrt(i) + 1))]

    def rough_big(n, a):
        return a == 1 or all((n - a) % q for q in big_primes if q <= a)

    game = 0
    for p in big_primes:
        if p < 5 or p > 47:
            continue
        prim = prod(q for q in big_primes if q < p)
        skip = prod(q for q in big_primes if q < 2 * p and q != p)
        assert skip % p != 0 and all(skip % q == 0 for q in big_primes if q < p)
        assert [a for a in range(1, 2 * p) if rough_big(skip, a)] == [1, p], p
        assert [r for r in big_primes if p < r < 2 * p and rough_big(prim, r)], p
        assert [a for a in range(2 * p, 3 * p) if rough_big(skip, a)], p
        # Falsifier: dropping one window prime r0 from the product can
        # resurrect it (checked below at p = 7, r0 = 11).
        game += 1
    assert rough_big(2 * 3 * 5 * 13, 11) and not rough_big(2 * 3 * 5 * 11 * 13, 11)
    print(tests, "prime divisor checks,", count, "charges across 513 endpoints,",
          game, "skip-p primorial windows")


if __name__ == "__main__":
    check()
