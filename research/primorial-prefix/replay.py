#!/usr/bin/env python3
"""Independent exact prefix-sieve and middle-deadline regression.

Only finite checks. The large-Y arithmetic supply and all-n divergence
remain open. Python assertions MUST remain enabled.
"""
import math

if not __debug__:
    raise RuntimeError("Assertions disabled: do not use python -O")

K = 1 << 36

def primes_upto(M):
    s = bytearray(b'\x01') * (M + 1)
    s[0:2] = b'\x00\x00'
    for p in range(2, math.isqrt(M) + 1):
        if s[p]:
            s[p*p:M+1:p] = b'\x00' * ((M-p*p)//p+1)
    return [p for p in range(2,M+1) if s[p]]

def factors(x, ps):
    result = []
    for p in ps:
        if p*p > x:
            break
        if x % p == 0:
            result.append(p)
            while x % p == 0:
                x //= p
    if x > 1:
        result.append(x)
    return result

def primorial(Y):
    result = 1
    for p in primes_upto(Y):
        result *= p
    return result

def run(Y, multiplier):
    P = primorial(Y)
    n = multiplier * P
    D = math.isqrt(n-1)
    ps = primes_upto(math.isqrt(n))
    owners = {p:0 for p in factors(n,ps)}
    accepted = [0]
    new = {}
    old = {}
    for b in range(1,D+1):
        t = n-b
        fs = factors(t,ps)
        if not any(p in owners for p in fs):
            accepted.append(b)
            for p in fs:
                owners[p] = b
        if b <= Y or b*b >= n:
            continue
        for p in fs:
            if n%p in (0,1):
                continue
            # All OTHER prime factors are >b; multiplicity of p
            # does not matter, since p itself must be atomic.
            cofactors = factors(t//p, ps)
            if not all(q>b for q in cofactors):
                continue
            new.setdefault(p,b)
            if n%p>Y:
                old.setdefault(p,b)
    assert all(a<=1 or a>Y for a in accepted), (Y,multiplier)
    for p,b in new.items():
        c = owners.get(p)
        assert c is not None and Y < c <= b and c*c < n, (n,p,b,c)
        assert p > Y and n%p not in (0,1)
    if n<=30030:
        gcd_accepted = [0]
        for b in range(1,D+1):
            if all(math.gcd(n-b,n-c)==1 for c in gcd_accepted):
                gcd_accepted.append(b)
        assert gcd_accepted==accepted
    middle = [c for c in accepted if Y<c and c*c<n]
    mass = sum(K//c for c in middle)
    newmass = sum(K//b for b in new.values())
    oldmass = sum(K//b for b in old.values())
    assert newmass>=oldmass
    extra = set(new)-set(old)
    extra_mass = sum(K//new[p] for p in extra)
    assert newmass-oldmass==extra_mass
    lower = sum(p<=b for p,b in new.items())
    tests=0
    summary=None
    Qs=sorted({Y+1,max(2,Y*Y),max(2,math.isqrt(D)),
               max(2,math.isqrt(n)//2),math.isqrt(n)+1,D+1})
    for Q in Qs:
        R=0
        while Q**(R+1)<=n:
            R+=1
        charged=sum(K//b for p,b in new.items() if p>=Q)
        assert charged<=R*mass,(n,Y,Q,R,charged,mass)
        tests+=1
        if Q==D+1:
            summary=(Q,R,charged,R*mass)
    return dict(Y=Y,k=multiplier,n=n,D=D,selected=len(middle),
        old=len(old),new=len(new),recovered=len(extra),
        recovered_mass=extra_mass,nonrough=lower,
        scaled_middle=mass,tests=tests,
        additive=summary,
        example=[(p,new[p],n%p) for p in sorted(extra)[:4]])

def main():
    print("Y k n D selected old new recovered recovered_mass p_le_b middle_scaled additive_bound example")
    anchors=[(Y,1) for Y in (5,7,11,13,17,19,23)]
    anchors += [(7,2),(7,3),(11,2),(13,2),(17,2)]
    total=0
    for Y,k in anchors:
        r=run(Y,k)
        total+=r["tests"]
        print(Y,k,r["n"],r["D"],r["selected"],r["old"],r["new"],
            r["recovered"],r["recovered_mass"],r["nonrough"],
            r["scaled_middle"],r["additive"],r["example"])
    print("PASS",len(anchors),"primorials/multiples,",total,
        "height thresholds; strict-middle membership, early exclusion, and new scaled charges")

if __name__ == "__main__":
    main()
