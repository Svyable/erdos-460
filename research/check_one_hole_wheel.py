#!/usr/bin/env python3
"""Independent actual gcd scans and exact rational checks for one omitted prime."""
from fractions import Fraction
from math import gcd, isqrt, lcm, prod

def need(ok, *context):
    if not ok:
        raise AssertionError(context)

def primes(D):
    return [p for p in range(2, D+1)
            if all(p % d for d in range(2, isqrt(p)+1))]

def powers(q, D):
    result = []
    a = 1
    while a <= D:
        result.append(a)
        a *= q
    return result

def scan(n, D):
    selected = [0]
    for a in range(1, min(D, n-1)+1):
        if all(gcd(n-a, n-b) == 1 for b in selected):
            selected.append(a)
    return selected[1:]

def potential(n, A, ps, selected):
    # PR 233: primes <= 2A owned at <= 2A, including the anchor.
    return prod(Fraction(p-1,p) for p in ps if p <= 2*A
                and (n % p == 0 or any(a <= 2*A and (n-a) % p == 0
                                       for a in selected)))

def replay(q,D,M):
    ps = primes(D)
    # A smaller independent prime-product construction.
    F = prod(p for p in ps if p != q)
    n = F*(q*(D+M+1)+1)
    need(n > max(D,M) and n % q, "height/wheel",q,D,M,n)
    need(all(n % p == 0 for p in ps if p != q), "wheel",q,D)
    selected = scan(n,D)
    expected = powers(q,D)
    need(selected == expected, "actual scan",q,D,M,selected,expected)
    mass = sum((Fraction(1,a) for a in selected),Fraction(0))
    need(mass <= Fraction(q,q-1), "mass",q,D,M,mass)
    for K in (0,1,17,1000,lcm(*selected)):
        scaled = sum(K//a for a in selected)
        if q >= 3:
            need(2*scaled <= 3*K, "scaled",q,D,M,K,scaled)
        if K and all(K % a == 0 for a in selected):
            need(Fraction(scaled,K) == mass, "exact scale",q,D,K)
    return 1

if __name__ == "__main__":
    rows = 0
    for q in (2,3,5,7,11):
        for D in range(0,97):
            for M in (0,17,1000000):
                rows += replay(q,D,M)
    need(scan(30,5) == [1], "q must be omitted")
    need(5 in scan(16,5), "additional omitted primes matter")
    for D in (128,512,2048):
        ps = primes(D)
        F = prod(p for p in ps if p != 3)
        # The square ensures 3 is also owned by the first positive offset.
        n = F*F*(3*D+1)
        selected = scan(n,D)
        need(selected == powers(3,D), "large wheel",D)
        need(n % 2 == 0 and n % 3 != 0, "fixed z=2",D)
        As = [1 << k for k in range(2, D.bit_length()) if 4*(1<<k)<=D]
        U = [potential(n,A,ps,selected) for A in As+[2*As[-1]]]
        s = [sum((Fraction(1,a) for a in selected if A<a<=2*A),Fraction(0)) for A in As]
        need(all(x>=y for x,y in zip(U,U[1:])), "potential monotonicity",D)
        need(sum(s) <= Fraction(3,2), "all shell mass",D)
        need(sum(U[i]-U[i+1] for i in range(len(As))) == U[0]-U[-1], "telescope",D)
        need(all(U[i] == prod(Fraction(p-1,p) for p in ps if p<=2*A)
                 for i,A in enumerate(As)), "full wheel potential",D)
        if D == 128:
            i = As.index(32)
            need(s[i] == 0, "empty shell beyond first hole")
            print("D=128,A=32: s=0, u=",str(U[i]),"drop=",str(U[i]-U[i+1]))
        print("D",D,"shells",len(As),"sum_u",float(sum(U[:-1])),
              "sum_shell_mass",str(sum(s)),"telescoping_drop",float(U[0]-U[-1]))
    print("PASS",rows,"actual wheel prefixes, three larger shell ledgers, exact rational controls")
