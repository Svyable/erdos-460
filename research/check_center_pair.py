from math import gcd, isqrt

def prime(d):
    return d > 1 and all(d%p for p in range(2,isqrt(d)+1))

def scan(Q,Y,e):
    chosen = [Q+e]
    for d in range(1-e, min(6*Y+12,Q)):
        if all(gcd(Q-d,m)==1 for m in chosen):
            chosen.append(Q-d)
    return {Q-m for m in chosen[1:]}

P=1
checks=0
first=None
for Y in range(2,100):
    if prime(Y):
        P *= Y
    for k in range(1,21):
        Q=k*P
        a,b=scan(Q,Y,0),scan(Q,Y,1)
        for d in range(1,min(Q,3*Y+1)):
            expected=gcd(Q-d,Q)==1 and (d==1 or gcd(Q-d,Q-1)==1)
            assert (d in a)==expected
            assert (d in b)==(expected and gcd(Q-d,Q+1)==1)
            if k==1 and d<=2*Y:
                assert (d in a and d in b)==(d==1 or prime(d) and Y<d)
            checks+=1
        if first is None and (b-a-{0}):
            first=(Y,Q,min(b-a-{0}))
print("paired checks, first new offset beyond cutoff",checks,first)
