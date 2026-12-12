"""Direct gcd replay and exact weighted controls, independent of Lean."""
from fractions import Fraction as F
from math import gcd, isqrt, prod


def check(b, msg):
    if not b:
        raise ValueError(msg)


def scan(n, anchor=True):
    S = [0] if anchor else []
    for a in range(1, n):
        if all(gcd(n-a, n-b) == 1 for b in S):
            S.append(a)
    return S


def bits(q):
    return q.bit_length()-1


def weight(S):
    return sum((F(1, b) for b in S if b), F())


check(weight(scan(6)) == F(6, 5) and weight(scan(6, False)) == F(61, 30), 'anchor')
check(scan(13) == [0, 1, 2, 6, 8, 12] and 13-3 == 2*5 and 61*2 > 8*5*bits(13), 'duplicate')
# Y=19 is a prefix control only.
prim = prod([2,3,5,7,11,13,17,19])
S = [0]
for a in range(1,150):
    hits = [b for b in S if gcd(prim-a,prim-b)>1]
    if a in (89,149):
        check(31 in hits,'primorial repeat')
    if not hits:
        S.append(a)
primes = [q for q in range(2, 451) if all(q%d for d in range(2,isqrt(q)+1))]
counts = [0,0,0,0]
for n in range(2,451):
    S = scan(n)
    tau = {q:b for b in S for q in primes if q<=n-b and (n-b)%q==0}
    small = [q for q in primes if q<=n]
    check(sum((n//q)*bits(q) for q in small) <= n*bits(n),'bit sum')
    for R in (1,2,3,4):
        by_owner = {}
        for p in small:
            for j in range(n//p):
                a = n%p + j*p
                if not 0<a<tau.get(p,n):
                    continue
                c = (n-a)//p
                for q in small:
                    if R*q>=p:
                        break
                    if q<=R or c%q or not 0<tau.get(q,n)<a:
                        continue
                    check((a-tau[q])%q==0, 'progression')
                    check(R*q*bits(p) <= 4*bits(q)*p,'transport')
                    by_owner.setdefault(tau[q],[]).append((F(bits(p),p),q,p,j))
                    counts[0]+=1
        tickets=[max(items) for items in by_owner.values()]
        counts[1]+=len(tickets)
        counts[2]+=sum(len(items)>1 for items in by_owner.values())
        counts[3]+=bool(by_owner) and R>1
        check(len(tickets)==len({q for _,q,_,_ in tickets}),'deduplication')
        check(R*sum((w for w,_,_,_ in tickets),F())<=8*bits(n),'aggregate')
check(min(counts)>0,'nonvacuity')
print('PASS', *counts, 'incidences / maxima / reused owners / nonempty R>1 cases')
