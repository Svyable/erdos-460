from fractions import Fraction
from math import gcd, isqrt

def minfac(m):
    if m == 1: return 1
    for p in range(2,isqrt(m)+1):
        if m%p == 0: return p
    return m

def scan(n, anchor):
    taken = [n] if anchor else []
    selected = set()
    for m in range(n-1,0,-1):
        if all(gcd(m,b)==1 for b in taken):
            taken.append(m); selected.add(m)
    return selected

def check():
    cases = strict = rejected = 0
    for n in range(2,101):
        fac = {m:minfac(m) for m in range(1,n)}
        scans = [scan(n,b) for b in (False,True)]
        primes = [p for p in range(2,n) if fac[p]==p]
        charge = sum((Fraction(1,p) for p in primes),Fraction())
        def weight(S): return sum((Fraction(1,n-m) for m in S),Fraction())
        for L in (1,3,7,max(1,isqrt(n-1))):
            for D in (isqrt(n-1),n-1):
                for F in (1,2,4):
                    for J in (1,2,3,5):
                        for B in (0,L//J):
                            U={m for m in fac if L<=n-m<=D}
                            deep={m for m in U if m==1 or F*(n-m)<fac[m]}
                            rel={m for m in U if m==1 or n-m<J*fac[m]}
                            fringe={m for m in U-deep if B<fac[m] and n-m<J*fac[m]}
                            cells={(p,j) for p in primes if p>B for j in range(J) if (m:=p*max(0,n//p-j)) in U-deep and fac[m]==p}
                            codes={(fac[m],(n-m)//fac[m]) for m in fringe}
                            if codes!=cells or len(codes)!=len(fringe): raise AssertionError((n,L,D,F,J,B,'bijection'))
                            if deep-rel or rel-deep!=fringe: raise AssertionError((n,L,D,F,J,B,'split'))
                            bill=sum((Fraction(1,n-p*(n//p-j)) for p,j in cells),Fraction())
                            if weight(rel)!=weight(deep)+bill: raise AssertionError((n,L,D,F,J,B,'weight'))
                            err=Fraction(B,L)+charge/J+bill
                            for A in scans:
                                if abs(weight(A&U)-weight(rel))>err: raise AssertionError((n,L,D,F,J,B,'error'))
                                rejected+=bool(rel-A)
                            strict+=bool(fringe); cases+=1
    print(f'{cases} exact cases; {strict} nonempty fringes; {rejected} scan cases with rejected relaxed candidates')
if __name__=='__main__': check()
