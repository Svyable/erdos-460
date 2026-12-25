"""Next-wheel-hole tariff: exact finite arithmetic; analytic replacement remains written.
Both boolean conventions, literal prefix, no statistical independence assumption.
"""
from collections import Counter
from fractions import Fraction as F
from math import gcd, prod

P = (2, 3, 5, 7, 11, 13, 17)
D = 18
M = prod(P)
masks = [0] * M
for i, p in enumerate(P):
    for r in range(0, M, p):
        masks[r] |= 1 << i

def direct(n, b):
    s = [0] if b else []
    for a in range(1, D + 1):
        if all(gcd(n-a, a-z) == 1 for z in s):
            s.append(a)
    return s

def check(b):
    counts = [Counter() for p in P]
    strict = 0
    maxhole = 0
    for n in range(M):
        used = masks[n] if b else 0
        s = [0] if b else []
        cost = [0] * len(P)
        for a in range(1, D+1):
            mask = masks[(n-a) % M]
            if a == 1 or not (used & mask):
                s.append(a)
                if mask:
                    idx = (mask & -mask).bit_length()-1
                    if P[idx] <= a:
                        cost[idx] = a
                used |= mask
        # Independent direct gcd scan: include boundary and deterministic sample.
        if n < 1024 or n % 997 == 0:
            if s != direct(n+M, b):
                raise ValueError("prefix disagreement")
        for i, p in enumerate(P):
            a = cost[i]
            if not a and not (used & (1 << i)):
                a = D+1 + ((n-D-1) % p)
                start = a
                forbid = used | ((1 << i)-1)
                while masks[(n-a) % M] & forbid:
                    a += p
                    if a > D+M:
                        raise ValueError("CRT wheel failed")
                if a > start:
                    strict += 1
                maxhole = max(maxhole, a)
            if a:
                counts[i][a] += 1
    if not strict or maxhole > D+M:
        raise ValueError("wheel exclusions not load-bearing")
    # Fixed original rows of the 379/200 limiting mixed-ledger majorant.
    total = F(379,200)
    prev = 1
    k = 1
    for p, row in zip(P, counts):
        prev *= p
        L = prev // k
        original = F(1,L) + sum((F(k,prev*d) for d in range(p,L)), F(0))
        improved = sum((F(c,M*a) for a,c in row.items()), F(0))
        if improved >= original:
            raise ValueError("unexpected non-improving row")
        total += improved - original
        k *= p-1
        print(b,p,"wheel",float(improved),"old",float(original))
    print(b,"max hole",maxhole,"strict exclusions",strict,"bound",total,float(total))
    return total

if __name__ == "__main__":
    a,u=check(True),check(False)
    if not (a < F(22,25) and u < F(6,5)):
        raise ValueError("sharper rational bound missed")
    if a != F(9335616443956780103110674081580016978754217658228090529775660037157026899920682460238411777575867701985592374448595457948008156798471593279314318344361717,10645473721690506193468469481391270193872082849808143162125856357960135525012684657377105705536432713696930202771566890639728062377471167668306194224480000):
        raise ValueError("anchored exact value differs")
    if u != F(54069497273903135030602938102950027103321183004079765295760369117048095018282964743653237853598694180288032287522412522983021692344518458444692633,45294829296019026333601954125392733428050838079527165775370980579497622205386597217986825283058229735235841277767050404295616435373852466929360000):
        raise ValueError("unanchored exact value differs")
