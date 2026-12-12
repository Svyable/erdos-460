#!/usr/bin/env python3
"""Exact strict anchored-greedy prime-hole shell checks (safe under python -O).

For T=4A, n=c*prod_{p<=T,p!=3}p with c in {1,2}, n%3=2.
The actual prefix through T must consist precisely of powers of three.
The recorded finite ratios are reproducible falsifiers of a proposed
restricted dyadic-shell potential inequality, NOT of Erdős #460.
"""
from fractions import Fraction
from math import gcd, prod
import sys


def need(condition, explanation):
    if not condition:
        raise AssertionError(explanation)


def primes_up_to(N):
    sieve = bytearray(b"\x01") * (N + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, int(N**0.5) + 1):
        if sieve[p]:
            sieve[p*p:N+1:p] = b"\x00" * ((N-p*p)//p + 1)
    return [p for p in range(2, N+1) if sieve[p]]


def endpoint(T):
    P = prod(p for p in primes_up_to(T) if p != 3)
    n = P if P % 3 == 2 else 2*P
    need(n % 3 == 2, "prime-hole residue")
    need(T < n, "strict finite cutoff")
    return n


def greedy_prefix(n, T):
    # Genuine greedy, not a relaxed residue-model or free prime assignment.
    chosen = [0]
    for a in range(1, T+1):
        if all(gcd(n-a, n-b) == 1 for b in chosen):
            chosen.append(a)
    return chosen[1:]


def powers_of_three(T):
    out, a = [], 1
    while a <= T:
        out.append(a)
        a *= 3
    return out


def potential(A, primes):
    # 3 is not acquired in the strict prefix: n=2 mod 3 and
    # every selected offset is a power of 3 (1 included).
    return prod((Fraction(p-1, p) for p in primes if p != 3 and p <= 2*A),
                start=Fraction(1))


def check_instance(A):
    T = 4*A
    ps = primes_up_to(T)
    n = endpoint(T)
    actual = greedy_prefix(n, T)
    expected = powers_of_three(T)
    need(actual == expected,
         f"A={A}: actual anchored greedy prefix {actual} != {expected}")
    for a in actual:
        need(gcd(n, a) == 1, f"A={A}: anchor conflict at {a}")
        need(all((n-a) % p != 0 for p in ps),
             f"A={A}: selected translate not T-rough at {a}")
    for a in range(1, T+1):
        if a not in actual:
            # Every omitted row is blocked already by the anchor.
            need(gcd(a, n) != 1, f"A={A}: missed eligible offset {a}")
    shell_mass = sum((Fraction(1, a) for a in actual if A < a <= 2*A),
                     Fraction(0))
    u = potential(A, ps)
    v = potential(2*A, ps)
    drop = u - v
    need(drop >= 0, "potential must decrease")
    need(shell_mass <= Fraction(1, A),
         f"A={A}: one-power-per-dyadic-shell bound")
    ratio = (shell_mass + 2*drop) / u
    # A=16 already violates c=1/2,C=2, well above the anchor cutoff z(n)=2.
    if A >= 16:
        need(shell_mass + 2*drop < u/2,
             f"A={A}: expected restricted-shell falsifier did not fire")
    return n, actual, shell_mass, u, drop, ratio


def main():
    for A in (8, 16, 32, 64, 128, 256):
        n, sel, s, u, drop, ratio = check_instance(A)
        print(
            f"A={A:>3} T={4*A:>4} digits(n)={len(str(n)):>3}"
            f" z(n)=2 selected={sel} shell={float(s):.8f}"
            f" u={float(u):.8f} drop={float(drop):.8f}"
            f" (s+2drop)/u={float(ratio):.6f}")
    # Boundary: 3 would be anchor-blocking if it divided n.
    n=endpoint(64)
    need(gcd(n,3)==1 and gcd(n*3,3)==3,
         "anchor-hole versus anchor-covered control")
    # Strong exact finite witness.
    n, actual, s, u, d, _ = check_instance(16)
    need(n == 78192254239604647322180, "published reproducible endpoint")
    need(actual == [1,3,9,27], "explicit strict prefix")
    need(s + 2*d < u/2, "exact restricted shell potential inequality fails")
    print("PASS: strict anchored history, positive/falsifier/boundary controls")
    return 0


if __name__ == "__main__":
    sys.exit(main())
