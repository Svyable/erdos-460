from math import gcd, prod, isqrt
from itertools import product
from fractions import Fraction
from collections import defaultdict


def require(ok, data):
    if not ok:
        raise RuntimeError(data)


def primes(D):
    return [p for p in range(2,D+1) if all(p%q for q in range(2,isqrt(p)+1))]


def scan(n,D):
    B=[0]
    for d in range(1,D+1):
        if all(gcd(n-d,n-b)==1 for b in B):
            B.append(d)
    return tuple(B)


def safe_and_hits(B,D,ps):
    bad = [d for d in range(D+1) if d not in B]
    safe=[]; hits=[]
    for p in ps:
        allowed=tuple(r for r in range(p) if sum(b%p==r for b in B)<=1)
        safe.append(allowed)
        hits.append({r: sum(1<<i for i,d in enumerate(bad)
                            if d%p==r and any(b<d and b%p==r for b in B))
                     for r in allowed})
    return safe,hits,(1<<len(bad))-1


def exact_boxes(B,D,ps,observed):
    safe,hits,goal=safe_and_hits(B,D,ps)
    actual=set()
    for rs in product(*safe):
        union=0
        for j,r in enumerate(rs):
            union |= hits[j][r]
        if union==goal:
            actual.add(rs)
    require(actual==observed, ('exact mask',D,B,actual^observed))
    best=0; boxes=0
    for rs in observed:
        eligible=[hits[j][r] for j,r in enumerate(rs)]
        cover=[]
        for bits in range(1<<len(ps)):
            u=0
            for j,h in enumerate(eligible):
                if bits>>j&1: u|=h
            if u==goal: cover.append(bits)
        require(bool(cover),('cover',B,rs))
        mask=max(cover,key=lambda bits:prod(len(a) for j,a in enumerate(safe) if not bits>>j&1))
        choices=[(r,) if mask>>j&1 else safe[j] for j,r in enumerate(rs)]
        size=prod(map(len,choices))
        require(size<=len(observed),('box size',B,rs,size))
        require(all(row in observed for row in product(*choices)),('box inclusion',B,rs))
        best=max(best,size); boxes+=1
    return boxes,best


def main():
    scans=boxes=0; largest=(0,None)
    for D in range(12):
        ps=primes(D); Q=prod(ps); groups=defaultdict(set)
        for n in range(D+1,D+1+Q):
            B=scan(n,D); groups[B].add(tuple(n%p for p in ps)); scans+=1
        for B,rs in groups.items():
            b,size=exact_boxes(B,D,ps,rs); boxes+=b
            if size>largest[0]: largest=(size,(D,B,len(rs)))
    require(scan(4,2)==(0,1) and scan(3,2)==(0,1,2),'coverage necessary')
    safe,hits,goal=safe_and_hits((0,1),2,[2])
    require(safe==[(0,1)] and hits[0][1]==0 and goal==1,'safety-only falsifier')
    require(largest[0]>1,('nontrivial release',largest))
    for D in range(1,22):
        for n in (D*D+1,(D+1)**2):
            require(isqrt(n-1)==D,(n,D))
            B=scan(n,D)
            require(B==tuple(a for a in scan(n,n-1) if a<=D),('prefix',n,D))
            w=sum((Fraction(1,a) for a in B if a),Fraction(0))
            full=sum((Fraction(1,a) for a in scan(n,n-1) if a),Fraction(0))
            require(w<=full,('weight',n,D))
    print(f'PASS {scans} exhaustive residue endpoints; {boxes} locked-cover boxes; 42 square-shell boundaries; max box {largest}')


if __name__=='__main__': main()
