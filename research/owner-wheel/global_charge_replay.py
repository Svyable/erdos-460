"""Independent exact-integer controls for the owner-to-prime charge.

No theorem is inferred from finite data. Tests anchored strict 0<a<n;
the witness owner is positive and selected, and its prime divides n-b.
"""
from collections import defaultdict
from functools import lru_cache
from math import gcd, isqrt, prod

@lru_cache(None)
def pf(x):
    out = []
    p = 2
    while p * p <= x:
        if x % p == 0:
            out.append(p)
            while x % p == 0:
                x //= p
        p += 1 if p == 2 else 2
    if x > 1:
        out.append(x)
    return tuple(out)

def check(n, stop):
    Y = max(pf(n), default=1)
    A = {0}
    used = {p: 0 for p in pf(n)}
    omitted = defaultdict(list)
    assigned = {}
    multi = defaultdict(list)
    for a in range(1, min(n, stop+1)):
        rem = n-a
        fac = pf(rem)
        selected = all(p not in used for p in fac)
        if n <= 2400:
            assert selected == all(gcd(rem,n-b)==1 for b in A)
        if a >= 8 and 3*Y < a and all(a < 4*p for p in fac):
            if not selected:
                witnesses = []
                for p in fac:
                    b = a-2*p
                    if 0 < b and b in A and 2*b < a:
                        assert p in pf(n-b)
                        witnesses.append((b,p))
                assert witnesses, (n,a,'missing owner')
                # Any prime appears with exactly one selected owner and
                # can only target a=b+2p once.
                b,p = min(witnesses,key=lambda x:x[1])
                assert p not in assigned, (n,a,assigned[p])
                assigned[p]=(b,a)
                omitted[a].append((b,p))
                multi[b].append((a,p))
        if selected:
            A.add(a)
            for p in fac:
                assert p not in used
                used[p] = a
    for i in range(0, max(1,stop.bit_length())):
        L = 1 << i
        U = min(stop, (2 << i)-1)
        if U < L:
            continue
        obs=[a for a in omitted if L <= a <= U]
        # This is the exact finite theorem's bin, with strict lower edge.
        band={p for p in range(2,U+1) if L < 4*p and 2*p <= U and len(pf(p))==1 and pf(p)[0]==p}
        charges=[omitted[a][0][1] for a in obs]
        assert len(set(charges))==len(charges)
        assert set(charges)<=band, (n,L,U,charges,band)
        assert len(obs)<=len(band)
    return len(omitted), multi

if __name__ == '__main__':
    total=0
    for n in range(6,2401,6):
        c,_=check(n,min(n-1,220))
        total+=c
    ps=[2,3,5,7,11,13,17,19,23]
    for t in range(4,len(ps)+1):
        n=prod(ps[:t])
        c,m=check(n,isqrt(n-1))
        print('primorial',ps[t-1],'omitted',c,'max owner multiplicity',
              max((len(v) for v in m.values()),default=0))
        if ps[t-1]==19:
            assert (89,29) in m[31] and (149,59) in m[31],m[31]
    for p in range(2,30):
        a=4*p
        b=a-2*p
        assert b==2*p and not (2*b<a)  # strict boundary
    print('400 anchored endpoints and 6 primorials; all band charges distinct',
          'total small omissions', total)
