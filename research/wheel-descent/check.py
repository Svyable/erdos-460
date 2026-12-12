#!/usr/bin/env python3
"""Exact finite checks of the positive-wheel descent; no asymptotic sampling."""
from fractions import Fraction
from math import gcd, prod, isqrt


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def primes(Y):
    return [p for p in range(2, Y+1) if all(p%d for d in range(2,isqrt(p)+1))]


def scan(n, D):
    # Include unweighted anchor 0. Strict positive offsets only.
    selected = [0]
    for a in range(1, min(D+1,n)):
        if all(gcd(n-a,n-b)==1 for b in selected):
            selected.append(a)
    return selected[1:]


def scan_prime_events(n,D):
    # Only primes <=D can divide the positive gap between two
    # different marks in this prefix. No need to factor huge marks.
    used = {p for p in primes(D) if n%p==0}
    out = []
    for a in range(1,min(D+1,n)):
        hits = {p for p in primes(D) if (n-a)%p==0}
        if not hits & used:
            out.append(a)
            used |= hits
    return out


def predicted(s,Y):
    return scan(s,s-1) + ([s+1] if s+1<=Y else []) + [
        s+p for p in primes(Y-s) if p>s]


def harmonic(xs):
    return sum((Fraction(1,a) for a in xs),Fraction())


def tail(s,Y):
    return ([s+1] if s+1<=Y else []) + [s+p for p in primes(Y-s) if p>s]


def check_case(M,Y,s):
    n=M+s
    actual=scan(n,Y)
    check(actual==scan_prime_events(n,Y),(M,Y,s,"independent scan"))
    expect=predicted(s,Y)
    check(actual==expect,(M,Y,s,actual,expect))
    check(harmonic(actual)==harmonic(scan(s,s-1))+harmonic(tail(s,Y)),
          (M,Y,s,"weight"))
    for p in primes(s):
        owners=[a for a in [0]+actual if a<s and (n-a)%p==0]
        check(len(owners)==1,(M,Y,s,p,"small owner"))
        check(owners[0]<=s-p,(M,Y,s,p,owners,"deadline"))
    if n<=5000:
        check(harmonic(actual)<=harmonic(scan(n,n-1)),(M,Y,s,"full lower"))
    return len(actual),len([a for a in range(s+2,min(2*s,Y)+1) if a not in actual])


def main():
    cases=bits=selected=transient=0
    for Y in range(2,61):
        P=prod(primes(Y))
        for k in (1,2,3,17):
            M=k*P
            if M<=Y:
                continue
            for s in range(2,Y+1):
                r,t=check_case(M,Y,s)
                cases+=1
                bits+=Y
                selected+=r
                transient+=t
    # Positive: strict strengthening over the already known d>2s tail.
    check(scan(2313,11)==[1,2,4,8,10], "positive fixture")
    # s=Y and s+1=Y boundaries.
    check(scan(35,5)==scan(5,4),"center at end")
    check(scan(34,5)==scan(4,3)+[5],"next at end")
    # Dropping s>=2 really fails: at n=31, a=1 is selected.
    check(scan(31,5)==[1,2] and predicted(1,5)!=[1,2],"unit shift")
    # Dropping full wheel hypothesis: search smallest tuple by Y,M,s.
    witness=None
    for Y in range(2,12):
        for M in range(Y+1,100):
            if all(M%p==0 for p in primes(Y)):
                continue
            for s in range(2,Y+1):
                if scan(M+s,Y)!=predicted(s,Y):
                    witness=(M,Y,s,scan(M+s,Y),predicted(s,Y))
                    break
            if witness:
                break
        if witness:
            break
    check(witness==(3,2,2,[1,2],[1]),
          "wheel hypothesis falsifier")
    print("PASS",cases,"wheel prefixes,",bits,"selection bits,",selected,
          "selected offsets,",transient,"transient rejections")
    print("Wheel-drop falsifier (M,Y,s,actual,predicted):",witness)
    print("PASS unit-shift falsifier; strict center/next boundaries; exact weights")


if __name__=="__main__":
    main()
