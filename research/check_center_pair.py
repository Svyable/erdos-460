from fractions import Fraction
from math import gcd, isqrt

def prime(d):
    return d > 1 and all(d%p for p in range(2,isqrt(d)+1))

def scan(Q,Y,e):
    chosen = [Q+e]
    for d in range(1-e, min(max(12*Y+30,106),Q)):
        if all(gcd(Q-d,m)==1 for m in chosen):
            chosen.append(Q-d)
    return {Q-m for m in chosen[1:]}

P=1
checks=0
first=None
counts=[0,0,0]
for Y in range(2,100):
    if prime(Y):
        P *= Y
    for k in range(1,59 if Y==2 else 21):
        Q=k*P
        a,b=scan(Q,Y,0),scan(Q,Y,1)
        for d in range(1,min(Q,3*Y+1)):
            expected=gcd(Q-d,Q)==1 and (d==1 or gcd(Q-d,Q-1)==1)
            assert (d in a)==expected
            assert (d in b)==(expected and gcd(Q-d,Q+1)==1)
            if k==1 and d<=2*Y:
                assert (d in a and d in b)==(d==1 or prime(d) and Y<d)
            checks+=1
        direct={d for d in a if gcd(Q-d,Q+1)>1}
        new=b-a-{0}
        indirect=a-b-direct
        assert direct.isdisjoint(b)
        if Q==116:
            assert 5 in direct and 39 in new and 105 in indirect
        for i,ds in enumerate((direct,new,indirect)):
            counts[i]+=len(ds)
            if ds:
                assert direct
                assert min(direct)+1 >= 2*(Y+1)
                assert min(ds) >= min(direct)+2*i*(Y+1)
        if k==1:
            t=((Y+1).bit_length()-1)//2
            assert t*len(direct)<=Y
            if t:
                assert sum(Fraction(1,d) for d in direct)<=Fraction(1,2*t)
        if first is None and (b-a-{0}):
            first=(Y,Q,min(b-a-{0}))
print("paired checks, first new offset beyond cutoff",checks,first)
assert all(counts)
print("direct, released, indirect",counts)
