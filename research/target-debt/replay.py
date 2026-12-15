"""Independent exact scan of target-conditioned debt and dominance."""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt


def need(x, *ctx):
    if not x:
        raise AssertionError(ctx)


def factors(m):
    if m <= 1:
        return set()
    out = set()
    d = 2
    while d*d <= m:
        if m % d == 0:
            out.add(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        out.add(m)
    return out


def scan(n, D, safe):
    S = [0]
    for a in range(1, min(D+1, n)):
        if safe(a) and all(gcd(n-a, n-b) == 1 for b in S):
            S.append(a)
    return S


def events(n, D, safe):
    U = factors(n)
    S = [0]
    for a in range(1, min(D+1, n)):
        fs = factors(n-a)
        if safe(a) and not U & fs:
            S.append(a)
            U |= fs
    return S


def test(n, T, D, actual):
    safe = lambda a: all(t == a or gcd(n-a, n-t) == 1 for t in T)
    M = scan(n, D, safe)
    need(M == events(n, D, safe), n, T, "masked events")
    need(set(T) <= set(M), n, T, "masked target")
    removed = [b for b in range(1,D+1) if not safe(b)]
    unpaid = [b for b in removed
              if all(c >= b or gcd(n-b,n-c)==1 for c in M)]
    real = set(T) <= set(actual)
    need(real == (not unpaid), n,T,"equivalence")
    mismatch = [a for a in range(1,D+1) if (a in M)!=(a in actual)]
    need((mismatch[0] if mismatch else None)==(unpaid[0] if unpaid else None),
         n,T,"first disagreement")
    count = 0
    if real:
        W = sum((Fraction(1,a) for a in actual if a), Fraction())
        WT = sum((Fraction(1,t) for t in T), Fraction())
        for b in removed:
            if b >= min(T) or gcd(n-b,n)>1:
                continue
            opts = {p for p in factors(n-b) if p<b and all((n-t)%p for t in T)}
            paid = [(c,p) for c in actual if 0<c<b
                    for p in opts if (n-c)%p==0]
            need(paid, n,T,b,"external debt")
            if len(opts)==1:
                p=next(iter(opts))
                need(any(c<=b-p for c,_ in paid),n,T,b,p,"deadline")
                need(WT+Fraction(1,b-p)<=W,n,T,b,p,"joint weight")
                count += 1
    return int(real), int(bool(unpaid)), count


if __name__ == "__main__":
    N=[0,0,0,0]
    for n in range(3,101):
        actual=scan(n,n-1,lambda _:True)
        need(actual==events(n,n-1,lambda _:True),n,"actual scan")
        elig=[a for a in range(1,n) if gcd(n-a,n)==1]
        for k in (1,2):
            if k==2 and n>45:
                continue
            for T in combinations(elig,k):
                if any(gcd(n-a,n-b)>1 for a,b in combinations(T,2)):
                    continue
                D=max(T)
                r=test(n,T,D,actual)
                N[0]+=1
                for i,x in enumerate(r,1):
                    N[i]+=x
    # A static anchor-eligible option exists for every removed row, but
    # not every option is acquired in the masked chronological history.
    n,t=73,60
    safe=lambda b:b==t or gcd(n-b,n-t)==1
    R=[b for b in range(1,t) if not safe(b)]
    M=scan(n,t,safe)
    need(R==[8,21,34,47],R)
    need(all(any(safe(c) and gcd(n-c,n)==1 and gcd(n-c,n-b)>1
                 for c in range(1,b)) for b in R),"static feasible")
    need(not any(c<8 and gcd(n-c,n-8)>1 for c in M),"first debt 8")
    need(3 not in M and gcd(n-3,n-8)>1,"unacquired option")
    need(t not in scan(n,t,lambda _:True),"actual target absent")

    n=1568
    S=scan(n,39,lambda _:True)
    need(S==events(n,39,lambda _:True),"fixture dual")
    need(39 in S and 17 not in S and 11 not in S,"dominance fixture")
    need(gcd(n-17,n)==gcd(n-17,n-1)==1,"passes both seeds")
    need(factors(n-39)=={11,139} and all(4*p>39 for p in factors(n-39)),"quarter")
    need({q for q in factors(n-11) if q<=11}<=(factors(n-17)),"virtual witness")
    need(11 in factors(n-39) and 39==17+2*11,"only predecessor")
    need(39*39<n and 39>3*max(factors(n)),"strict middle")
    # Joint exclusion, but neither target alone inherits both small factors.
    n,b,T=11,5,(7,8)
    need(gcd(n-7,n-8)==1 and all(gcd(n-t,n)==1 for t in T),"valid pair")
    need(factors(n-b)=={2,3} and
         all(not factors(n-b)<=factors(n-t) for t in T),"not individual dominance")
    need(factors(n-b)<=set.union(*(factors(n-t) for t in T)),"joint dominance")
    need(not set(T)<=set(scan(n,n-1,lambda _:True)),"joint impossible")
    # Singleton debt adds weight to a genuine target on the same n.
    need(test(13,(8,),8,scan(13,12,lambda _:True))[2]>0,"singleton cost fixture")
    print("PASS: valid families, actual target families, failed families, singleton debts:",*N)
    print("PASS: n=73 static-option falsifier; n=1568 quarter gain; n=11 joint exclusion; n=13 cost")
