"""Independent exact replay of chronological prime-product cuts.
All sums use Fraction; checks remain active under python -O.
"""
from fractions import Fraction as Q
from math import gcd, prod
from functools import lru_cache
from itertools import combinations

def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)

@lru_cache(None)
def factors(m):
    ans = []
    q = 2
    while q*q <= m:
        if m % q == 0:
            ans.append(q)
            while m % q == 0:
                m //= q
        q += 1
    if m > 1:
        ans.append(m)
    return tuple(ans)

def history(n):
    actual, owners = [], {}
    for a in range(n):
        ps = factors(n-a)
        if not any(q in owners for q in ps):
            actual.append(a)
            owners.update((q,a) for q in ps)
    literal = []
    for a in range(n):
        if all(gcd(n-a,n-b) == 1 for b in literal):
            literal.append(a)
    require(actual == literal, ("history",n))
    return actual,owners

def mask(Z,R,p,q):
    return q != p and Z < q and R*q < p

def neighbors(n,tau,Z,R,p,j):
    a = n%p+j*p
    return frozenset(tau[q] for q in factors(n//p-j)
                     if mask(Z,R,p,q) and 0 < tau[q] < a)

def product_sift(n,tau,Z,R,p,j,B,L):
    return gcd(n//p-j,prod(q for q,b in tau.items()
                if mask(Z,R,p,q) and 0 < b < L and b not in B)) == 1

def main():
    actual,tau = history(47)
    require(actual == [0,1,2,4,6,10,16,18,28,30,34,36,40,46], "n47 scan")
    require(tau[7]==40 and tau[3]==2 and tau[2]==1, "n47 owners")
    require(neighbors(47,tau,2,1,7,0)=={2}, "masked n47")
    require({tau[q] for q in factors(42) if 0<tau[q]<5}=={1,2}, "full n47")
    require(product_sift(47,tau,2,1,7,0,set(),1), "invalid freeze survivor")
    require(not product_sift(47,tau,2,1,7,0,set(),3), "correct grid")
    rowchecks=cuts=losses=0
    for n in range(2,101):
        A,tau=history(n)
        for Z,R in [(0,1),(1,1),(2,1),(3,2),(5,3)]:
            rows=[]
            for p in sorted(tau):
                for j in range(n//p):
                    a=n%p+j*p
                    N=neighbors(n,tau,Z,R,p,j)
                    markN={tau[q] for q in factors(n-a)
                           if mask(Z,R,p,q) and 0<tau[q]<a}
                    require(N==markN, ("cofactor",n,p,j))
                    rows.append((p,j,a,N,Q(1,1+a)))
            pools=[set(),set(A),{1},{2},set(A[::2]),set(A[1::2])]
            if n<=18:
                usable=sorted(set().union(*(r[3] for r in rows)))
                pools += [set(B) for k in range(len(usable)+1)
                          for B in combinations(usable,k)]
            for B in pools:
                trap=sift=reject=full=Q(0)
                for p,j,a,N,w in rows:
                    L=(Z+1)*(a//(Z+1))
                    d=product_sift(n,tau,Z,R,p,j,B,a)
                    f=product_sift(n,tau,Z,R,p,j,B,L)
                    require(d==f==(N<=B), ("grid",n,Z,R,p,j,B))
                    # Independently check the exact loss criterion at wider cutoffs.
                    L0=a//2
                    early=product_sift(n,tau,Z,R,p,j,B,L0)
                    new=any(mask(Z,R,p,q) and q in factors(n-a)
                            and 0<tau[q] and L0<=tau[q]<a and tau[q] not in B
                            for q in tau)
                    require((early and not d)==(early and new), ("loss",n,p,j))
                    losses+=int(early and not d)
                    trap+=w if N<=B else 0
                    sift+=w if f else 0
                    reject+=w if N and N<=B else 0
                    full+=w if not N else 0
                    rowchecks+=1
                require(trap==sift==reject+full, ("weighted cut",n,Z,R,B))
                cuts+=1
    print("PASS n=47 delayed target, strict mask, wide freeze falsifier, exact grid")
    print(f"PASS {rowchecks} row checks; {cuts} exact weighted cuts; {losses} actual wide-freeze losses")
    print("FINITE REPLAY ONLY; no analytic estimate")

if __name__=="__main__":
    main()

