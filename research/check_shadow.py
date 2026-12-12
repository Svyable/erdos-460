#!/usr/bin/env python3
"""Exact controls for ShadowCore.lean (Erdos 460 clean-room shadow geometry).

Direct greedy definition for n < 150; claimed-prime scan (equivalent:
a rejected iff some prime divisor of n-a was claimed by an earlier selected
offset or by the anchor n) for larger n.  Explicit raises so controls
survive python3 -O.
"""
from fractions import Fraction
from math import gcd

def check(cond, msg):
    if not cond:
        raise AssertionError(msg)

def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, int(p ** 0.5) + 1))

def prime_divisors(m):
    out, d = set(), 2
    while d * d <= m:
        if m % d == 0:
            out.add(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        out.add(m)
    return out

def selected_direct(n):
    B = [0]
    for a in range(1, n):
        if all(gcd(n - a, n - b) == 1 for b in B):
            B.append(a)
    return B

def selected_claimed(n):
    claimed = prime_divisors(n)  # anchor b = 0 claims primes dividing n
    B = [0]
    for a in range(1, n):
        ps = prime_divisors(n - a)
        if ps.isdisjoint(claimed):
            B.append(a)
            claimed |= ps
    return B

# equivalence of the two scans + all shadow claims, direct definition
for n in range(2, 150):
    B = selected_direct(n)
    check(B == selected_claimed(n), f"scan mismatch n={n}")
    Bs = set(B)
    check(1 in Bs, f"one_selected n={n}")
    for p in range(n // 2 + 1, n):
        if is_prime(p):
            check(n - p in Bs, f"upper_prime_forced n={n} p={p}")
    for a in range(1, n):
        if all((n - a) % p != 0 for p in range(2, a + 1) if is_prime(p)):
            check(a in Bs, f"rough_forced n={n} a={a}")
        if a not in Bs:  # shadow witness with p | a-b
            ok = False
            for b in B:
                if b < a and gcd(n - a, n - b) > 1:
                    g = gcd(n - a, n - b)
                    p = next(d for d in range(2, g + 1) if g % d == 0 and is_prime(d))
                    check((a - b) % p == 0, f"prime_shadow_dvd n={n} a={a} b={b}")
                    ok = True
                    break
            check(ok, f"shadow_witness n={n} a={a}")
    for p in range(2, 60):  # residue uniqueness
        if is_prime(p):
            cnt = sum(1 for a in B if a > 0 and a % p == n % p)
            check(cnt <= (0 if n % p == 0 else 1), f"residue_unique n={n} p={p}")

# simultaneity budget on genuine owners
for n in range(2, 300):
    for b in selected_claimed(n):
        ps = sorted(prime_divisors(n - b))
        for i in range(len(ps)):
            for j in range(i + 1, len(ps)):
                check((n - b) % (ps[i] * ps[j]) == 0,
                      f"simultaneous n={n} b={b}")

# boundary + falsifier controls
check(selected_direct(10) == [0, 1, 3, 9], "n=10 history")
check(5 not in selected_direct(10), "boundary p=n/2 not forced")
B = selected_claimed(30030)
check(B[:3] == [0, 1, 17], f"primorial shell falsifier {B[:5]}")
S = sum(Fraction(1, a) for a in B if a > 0)
print(f"n=30030 first selected {B[:8]} S~{float(S):.4f}")
for lo, hi in [(100, 1000), (1000, 5000)]:
    m = min((float(sum(Fraction(1, a) for a in selected_claimed(n) if a > 0)), n)
            for n in range(lo, hi))
    print(f"min S on [{lo},{hi}) = {m[0]:.4f} at n={m[1]} (computational only)")
print("PASS")
