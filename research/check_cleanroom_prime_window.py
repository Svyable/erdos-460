"""Independent exact anchored-gcd replay for the clean-room prime window.

Checks finite statements, not an all-n divergence or bounded subsequence.
"""
from fractions import Fraction
from math import gcd, prod


def is_prime(p):
    return p >= 2 and all(p % d != 0 for d in range(2, int(p ** .5) + 1))


def prime_product(Y):
    return prod(p for p in range(2,Y+1) if is_prime(p))


def scan(n, D):
    assert n >= 2 and 0 <= D < n
    selected = [0]
    rejected = {}
    for a in range(1,D+1):
        hits = [(b,gcd(n-a,n-b)) for b in selected
                if gcd(n-a,n-b)>1]
        if hits:
            rejected[a] = hits
        else:
            selected.append(a)
    return selected,rejected


def eligible_exception(n,Y,q):
    return any(is_prime(p) and Y < p and (n-1)%p == 0
               and q == 2*p+1 for p in range(Y+1,q))


def validate_prime_window(n,Y):
    assert 2 <= Y and n>3*Y and n % prime_product(Y)==0
    selected,rejected=scan(n,3*Y)
    for q in range(Y+1,3*Y+1):
        if not is_prime(q): continue
        claim = (n%q != 0 and not eligible_exception(n,Y,q))
        assert (q in selected)==claim, ('classification',n,Y,q,claim,
                                        rejected.get(q))
        if q in rejected and n%q != 0:
            assert any(b==1 for b,_ in rejected[q]), ('not-owner-1',n,Y,q)
            p=(q-1)//2
            assert q==2*p+1 and p>Y and is_prime(p) and (n-1)%p==0
    return selected,rejected


def check_all_small():
    count=0
    for Y in range(2,14):
        P=prime_product(Y)
        for k in range(1,min(200,30000//P)+1):
            n=k*P
            if n<=3*Y:continue
            validate_prime_window(n,Y)
            count+=1
    assert count >= 1500,count
    print('PASS exact prime-window iff on',count,'genuine anchored prefixes')


def check_primorial_prefix_period():
    count=0
    for D in range(1,11):
        P=prime_product(D)
        for n in range(D+1,D+51):
            # n and n+P have exactly the same residue mod every
            # possible prime divisor of any gap |a-b| <= D.
            A,_=scan(n,D)
            B,_=scan(n+P,D)
            assert A==B, ('prefix-period',n,D,P,A,B)
            count+=1
    print('PASS primorial-residue determination of prefixes:',count)


def check_sharpness():
    # All possible Y with P(Y)<=2520 have Y<=12.
    assert prime_product(12)<=2520<prime_product(13)
    examples=[]
    for n in range(2,2521):
        for Y in range(2,13):
            if 4*Y>=n or n%prime_product(Y):continue
            selected,rejected=scan(n,4*Y)
            for q in range(3*Y+1,4*Y+1):
                if not is_prime(q) or n%q==0 or q not in rejected:
                    continue
                if eligible_exception(n,Y,q):continue
                later=[(b,g) for b,g in rejected[q] if b>=2]
                if later:
                    examples.append((n,Y,q,later))
    assert examples and examples[0][0:3]==(2520,10,37),examples[:3]
    n,Y,q,later=examples[0]
    assert (11,13) in later and (n-11)%13==(n-37)%13==0
    selected,rejected=scan(n,40)
    assert selected==[0,1,11,13,17,19,29,31],selected
    assert 37 not in selected and not eligible_exception(n,Y,37)
    # No n<2520 with any admissible Y is a counterexample to
    # extending the classification to 4Y, within this audited range.
    print('PASS sharp 3Y boundary, first in exhaustive n<=2520 scan:',
          (n,Y,q,later[0]))


def check_double_owner():
    Y=20
    P=prime_product(Y)
    k=pow(P,-1,23*29)
    n=P*k
    assert (P,k,n)==(9699690,595,5771315550)
    S,R=validate_prime_window(n,Y)
    assert 47 not in S and 59 not in S
    assert (1,23) in R[47] and (1,29) in R[59]
    # Exact rational weight is for the FIRST 60 offsets only.
    prefix=sum((Fraction(1,a) for a in S if a>0),Fraction())
    assert prefix>1
    print('PASS CRT owner-1 double hit, Y20, n=',n,
          'selected-prefix<=60=',S,
          'truncated-prefix-cost=',round(float(prefix),9))


def check_smallest_positive_owner_counterexample():
    hits=[]
    for n in range(2,8):
        S,R=scan(n,n-1)
        for b in S:
            if b==0:continue
            blocked=[q for q in R if is_prime(q)
                     and any(owner==b for owner,_ in R[q])]
            if len(blocked)>=2:
                hits.append((n,b,blocked))
    assert hits==[(7,1,[3,5])],hits
    print('PASS least unrestricted positive-owner double-prime hit n=7')


def main():
    check_all_small()
    check_primorial_prefix_period()
    check_sharpness()
    check_double_owner()
    check_smallest_positive_owner_counterexample()
    print('PASS independent clean-room checks; no asymptotic conclusion')


if __name__=='__main__':
    main()
