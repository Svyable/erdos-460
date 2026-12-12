"""Exact controls for the power-delay transfer; no asymptotic tests."""
from fractions import Fraction as Q
from math import gcd, isqrt, prod


def check(ok, msg):
    if not ok:
        raise AssertionError(msg)


def factors(m):
    out = []
    p = 2
    while p*p <= m:
        if m % p == 0:
            out.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        out.append(m)
    return out


def trace(n):
    B = []
    owners = {}
    for a in range(1, isqrt(n-1)+1):
        if gcd(a, n) != 1 or any(gcd(n-a, n-b) != 1 for b in B):
            continue
        B.append(a)
        for p in factors(n-a):
            check(p not in owners, 'distinct owner')
            owners[p] = a
    return B, owners


def controls(n):
    B, owners = trace(n)
    D = isqrt(n-1)
    count = 0
    for L in (2, 3, 5, 7, 11, 17, D+1):
        # Use the exact integer multiplicity cap for p >= L: L^K < n.
        K, power = 0, 1
        while power*L < n:
            K += 1
            power *= L
        proper = [a for a in B if a >= L and any(p <= a for p in factors(n-a))]
        S = sum((Q(1,a) for a in proper), Q(0))
        H = {p:a for p,a in owners.items() if L <= p <= D}
        for J in (1, 2, 3, 5, 10):
            root = {p:a for p,a in H.items() if a < p}
            early = {p:a for p,a in H.items() if p <= a <= J*p}
            late = {p:a for p,a in H.items() if a > J*p}
            check(len(H) == len(root)+len(early)+len(late), 'partition')
            check(set(early.values()) <= set(proper), 'proper owners')
            for a in set(early.values()):
                ps = [p for p,b in early.items() if b == a]
                check(len(ps) <= K and (n-a) % prod(ps) == 0, 'height cap')
            w = lambda ps: sum((Q(1,p) for p in ps), Q(0))
            check(w(early) <= J*K*S, 'weighted early bound')
            check(w(root)+w(early) <= w(root)+J*K*S, 'early total')
            for T in (Q(0), Q(J,2), Q(J)):
                indiv = sum((max(Q(1,p)-T/a,0) for p,a in H.items()), Q(0))
                check(indiv >= (1-T/J)*w(late), 'late individual excess')
            count += 1
    return count


# Direct strict gcd scan, all small anchors and three nontrivial primorials.
num = sum(controls(n) for n in range(2,251))
num += sum(controls(n) for n in (2310,30030,510510))
# Actual strict greedy falsifier to suppressing multiplicity.
B, owners = trace(184)
check(B == [1,3,5,9] or B[:4] == [1,3,5,9], 'actual prefix')
a,p,q,J = 9,5,7,2
check(owners[p]==owners[q]==a, 'co-owner fixture')
check(p <= a <= J*p and q <= a <= J*q, 'two early prime labels')
check(Q(1,p)+Q(1,q) > Q(J,a), 'K=1 falsifier')
check(Q(1,p)+Q(1,q) <= Q(2*J,a), 'K=2 repairs')
# Root cannot be charged to proper budget: p=3 at a=1, n=70.
B, owners = trace(70)
check(owners[3]==1 and 3<=isqrt(69) and min(factors(69))>1, 'root boundary')
# Rational exponent checks for every sampled delta; no floating point.
for delta in (Q(1,100),Q(1,10),Q(1,2),Q(9,10)):
    alpha = 1-delta/8
    check(Q(2,3)<alpha<1,'sieve exponent range')
    check(1-delta+1-alpha-1 == -7*delta/8,'first error exponent')
    check(1-delta+1-alpha+2-3*alpha == -delta/2,'second error exponent')
print(f'PASS {num} exact cutoff/tariff controls; multiplicity, root, exponent controls')
