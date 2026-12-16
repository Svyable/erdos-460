"""Finite sanity checks for PrimorialRigidity.md; no external dependencies."""
from fractions import Fraction
from math import gcd, isqrt

N = 500
primes = [p for p in range(2, N + 2)
          if all(p % q for q in range(2, isqrt(p) + 1))]

def greedy(n, seed):
    used = [n] if seed else []
    out = []
    for a in range(1, n):
        m = n - a
        if all(gcd(m, b) == 1 for b in used):
            used.append(m)
            out.append(a)
    return out

def least_prime(m):
    return next((p for p in primes if m % p == 0), float("inf"))

def reciprocal_sum(terms):
    return sum(terms, Fraction())

def main():
    checks = 0
    for n in range(2, N + 1):
        a, b = greedy(n, True), greedy(n + 1, False)
        assert b == [1] + [d + 1 for d in a]
        Q = 1
        for D in range(2, n):
            if D in primes:
                Q *= D
            assert (not any(2 <= d <= D for d in a)) == (n % Q == 0)
            checks += 1
        p = next(p for p in primes if n % p)
        if p >= 3:
            assert [d for d in a if 2 <= d < min(n, 2*p)] == [
                q for q in primes if p <= q < min(n, 2*p) and n % q]
        pa = reciprocal_sum(Fraction(1,d) for d in a if least_prime(n-d) <= d)
        pb = reciprocal_sum(Fraction(1,d) for d in b if least_prime(n+1-d) <= d)
        loss = reciprocal_sum(Fraction(1,d*(d+1)) for d in a
                              if least_prime(n-d) <= d)
        gain = reciprocal_sum(Fraction(1,d+1) for d in a
                              if least_prime(n-d) == d+1)
        assert pb-pa == gain-loss
    print(f"{N-1} exact shift and proper-boundary identities; "
          f"{checks} primorial-prefix equivalences; first-band checks passed.")

if __name__ == "__main__":
    main()
