#!/usr/bin/env python3
"""Exact finite rough-cofactor supply / strict-middle owner replay.

No asymptotic claim; independent of Lean's proof and original greedy code.
"""
from math import gcd, isqrt
import sys
if not __debug__:
    raise RuntimeError("Assertions disabled; run without -O")
from fractions import Fraction

def primes_upto(limit):
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[0:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p:limit+1:p] = b'\x00' * ((limit-p*p)//p + 1)
    return [p for p in range(2, limit+1) if sieve[p]]

def factors(t, ps):
    acc = []
    for p in ps:
        if p*p > t: break
        while t % p == 0:
            acc.append(p)
            t //= p
    if t > 1: acc.append(t)
    return acc

def primorial(Y):
    result = 1
    for p in primes_upto(Y): result *= p
    return result

def replay(Y, max_b=None):
    n = primorial(Y)
    D = isqrt(n-1)
    if max_b is not None: D = min(D, max_b)
    ps = primes_upto(isqrt(n))
    anchors = set(factors(n, ps))
    owners = {p: 0 for p in anchors}
    middle = []
    claims = {}
    for b in range(1, D+1):
        t = n-b
        ff = factors(t, ps)
        ffset = set(ff)
        accepted = not any(p in owners for p in ffset)
        if accepted:
            for p in ffset: owners[p] = b
            if Y < b and b*b < n: middle.append(b)
        if b <= Y or b*b >= n: continue
        for p in ffset:
            if p in claims: continue
            if n % p == 0 or n % p <= Y: continue
            remaining = ff.copy()
            remaining.remove(p)
            if all(q > b for q in remaining):
                assert p not in anchors
                assert p >= 2
                claims[p] = b
    # Check each certified deadline has an actual *middle* greedy owner.
    for p, b in claims.items():
        c = owners.get(p)
        assert c is not None and Y < c <= b and c*c < n, (Y,n,p,b,c)
        assert (n-c) % p == 0 and n % p > Y
    # Independent small-input direct gcd scan of middle membership.
    if n <= 30030:
        accepted = [0]
        for b in range(1, D+1):
            if all(gcd(n-b,n-c) == 1 for c in accepted):
                accepted.append(b)
        assert middle == [b for b in accepted if b>Y and b*b<n]
    K = 1 << 36
    actual = sum(K//a for a in middle)
    genuinely_new = [(p,b) for p,b in claims.items() if p <= b]
    new_mass = sum(K//b for p,b in genuinely_new)
    result = []
    Qs = sorted({max(Y+1,2), max(2,Y*Y), max(2,isqrt(D)),
                 max(2,isqrt(n)//2), isqrt(n)+1, max(2,D//4)})
    for Q in Qs:
        R = 0
        while pow(Q,R+1) <= n: R += 1
        cc = [(p,b) for p,b in claims.items() if p >= Q]
        lhs = sum(K//b for p,b in cc)
        assert lhs <= R*actual, (Y,n,Q,R,lhs,actual)
        result.append((Q,R,len(cc),lhs,R*actual))
    return n,D,len(middle),len(claims),len(genuinely_new),new_mass,actual,result

def main():
    print("Y primorial D middle_selected all_claimed new_p_le_b new_mass Q R claims lhs_scaled cap_scaled lhs/cap")
    all_count = 0
    for Y in [5,7,11,13,17,19,23]:
        n,D,m,c,new_count,new_mass,W,results = replay(Y)
        all_count += c
        for Q,R,k,L,C in results:
            ratio = (float(Fraction(L,C)) if C else 0.)
            print(Y,n,D,m,c,new_count,new_mass,Q,R,k,L,C,f"{ratio:.6f}")
    print("PASS",len([5,7,11,13,17,19,23]),"primorial anchors",all_count,"distinct claimed primes; full strict-middle accounting")

if __name__ == '__main__': main()
