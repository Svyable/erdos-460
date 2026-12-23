"""Independent exact arithmetic tests. No numerical logarithms are needed."""
from fractions import Fraction
from math import gcd


def demand(test, info):
    if not test:
        raise ArithmeticError(info)


def factors(n):
    f = [n + 1] * (n + 1)
    for p in range(2, n):
        if f[p] > n:
            for t in range(p, n, p):
                f[t] = min(f[t], p)
    return f


def test(n):
    # log(2) lies between 1/2 and 1 by integrating 1/x on [1,2].
    # Thus log(u) >= floor(log2(u))/2 and log(n) <= ceil(log2(n)).
    f = factors(n)
    ages = range(1, (n + 1) // 2)
    def limit(u):
        return u * (u.bit_length() - 1) // (2 * (1 + (n - 1).bit_length()) ** 2)
    R = sum(Fraction(1, a) for a in range(1, n) if f[n-a] > a)
    for h in (lambda u: 0, limit, lambda u: limit(u)//2):
        m = [n-u-h(u) for u in ages]
        demand(len(m) == len(set(m)), n)
        s = sum(Fraction(1, u) for u in ages if f[n-u-h(u)] > u)
        demand(R-3 <= s <= R+2, (n, s, R))
    if n == 4096:
        used = []
        score = Fraction()
        for u in ages:
            for shift in range(limit(u)+1):
                m = n-u-shift
                if f[m] > u:
                    score += Fraction(1, u)
                    used.append(m)
                    break
        demand(len(used) > len(set(used)), 'failed to reuse a mark')
        demand(score > R+2, 'repeated-mark control did not fail')
        print('Repeated-mark counterexample', n, float(score), float(R))
    if n <= 256:
        for anchor in (False, True):
            chosen = [n] if anchor else []
            for a in range(1, n):
                m = n-a
                if all(gcd(m, k) == 1 for k in chosen):
                    chosen.append(m)
                if f[m] > a:
                    demand(m in chosen, (n, m, anchor))


for endpoint in (*range(1, 257), 1306, 2048, 4096, 8192):
    test(endpoint)
print('PASS at 260 endpoints including the empty interval and both scan conventions')
