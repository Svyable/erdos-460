from math import gcd, isqrt, prod

def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))

def check(n):
    q = next(p for p in range(2,n+2) if prime(p) and n%p)
    if q == 2: return
    owners = [n]
    for a in range(1,min(n,3*q)):
        actual = all(gcd(n-a,m)==1 for m in owners)
        predicted = a == 1 or (prime(a) and n%a != 0 and not (a >= 2*q+1 and prime((a-1)//2) and (n-1)%((a-1)//2)==0))
        if actual != predicted: raise AssertionError((n,q,a,actual,predicted))
        if actual: owners.append(n-a)
for n in range(3,20001): check(n)
for y in (5,11,17,23,29,47): check(prod(p for p in range(2,y+1) if prime(p)))
print('PASS: second window through strict 3q, 19998 inputs and 6 primorials')
