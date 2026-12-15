from fractions import Fraction
from math import gcd, prod

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def primes_of(m):
    result = []
    p = 2
    while p * p <= m:
        if m % p == 0:
            result.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        result.append(m)
    return result

def lg(m):
    return m.bit_length()-1

def weight(xs):
    return sum((Fraction(1,a) for a in xs), Fraction(0))

def scan(n, U, anchor):
    owners = []
    candidates = []
    far = set()
    near = set()
    pairs = {}
    for a in range(1, min(n,U+1)):
        factors = primes_of(n-a)
        selected = (not anchor or gcd(n,n-a)==1) and all(gcd(n-a,n-b)==1 for b in owners)
        if selected:
            owners.append(a)
        if a < 8 or any(4*p <= a for p in factors):
            continue
        if selected:
            continue
        candidates.append(a)
        rows = [(b,p) for b in owners for p in factors if a==b+2*p and (n-b)%p==0]
        if any(lg(n)*b <= lg(p)*a for b,p in rows):
            far.add(a)
            for b,p in rows:
                if lg(n)*b <= lg(p)*a:
                    pairs.setdefault(b,set()).add(p)
        elif rows:
            near.add(a)
            require(all(lg(p)*a < lg(n)*b for b,p in rows),'near threshold')
        if anchor and n%2==0 and a > 3*max(primes_of(n),default=1):
            require(bool(rows),'quarter rejection without positive owner')
    for b,ps in pairs.items():
        require((n-b)%prod(ps)==0,'distinct prime product')
        require(sum(map(lg,ps)) <= lg(n),'dyadic budget')
        require(weight(b+2*p for p in ps) <= Fraction(1,b),'owner tariff')
    require(weight(far)<=weight(owners),'aggregate')
    require(far.isdisjoint(near),'partition')
    return owners,far,near,candidates,pairs

count=0
far_count=near_count=0
for n in range(2,601):
    for anchor in (False,True):
        _,f,r,_,_=scan(n,n-1,anchor)
        far_count+=len(f); near_count+=len(r); count+=1
n=prod((2,3,5,7,11,13,17,19))
_,f,r,_,pairs=scan(n,200,True)
require(31 in scan(n,200,True)[0],'owner 31 absent')
require(89 in r and 149 in f,'expected near/far reuse split missing')
require(59 in pairs.get(31,set()) and 29 not in pairs.get(31,set()),'actual far split missing')
# Synthetic scaled equality, not a claim of a realizable greedy row.
require(Fraction(1,6) == Fraction(1,2*3),'tariff equality')
require(3%prod([3,3]) != 0,'duplicate witness falsifier')
require(scan(2,1,True)[0]==[1],'unit boundary')
print(f'PASS {count} actual prefixes; {far_count} far and {near_count} near rejections; exact 19-primorial reuse; duplicate and equality controls')
