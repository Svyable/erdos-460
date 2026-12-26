"""Independent exact controls for LocalPersistence.lean."""
from fractions import Fraction
from math import gcd, isqrt


def require(ok):
    if not ok:
        raise AssertionError("local persistence control failed")


def prime(x):
    return x >= 2 and all(x % j for j in range(2, isqrt(x) + 1))


def scan(n, anchor):
    prior = [n] if anchor else []
    for m in range(n - 1, 0, -1):
        if all(gcd(m, t) == 1 for t in prior):
            prior.append(m)
    return set(prior)


count = 0
for n in range(3, 501):
    Q = n-1
    H = Q.bit_length()
    for anchor in (False, True):
        A = scan(n, anchor)
        require(Q in A)
        for p in range(2, Q):
            if Q % p or not prime(p):
                continue
            for k in range(2, min(p, Q//p)):
                d = 1 + k*p
                J = (k-1).bit_length()
                if 2*H*(J+1) <= (p.bit_length()-1)*p and d < H*(H+1):
                    require(n-d not in A and (n-d) % p == 0 and d//p == k)
                    count += 1
require(count > 0)
for u in range(1, 11):
    if u <= 5:
        require(sum(Fraction(1,k) for k in range(2**u+1, 2**(2*u)+1)) >= Fraction(u,2))
    for D in (128,129,512):
        B = 2*D*u
        X = 2**B
        require(2*(40*X)*(2*u+1) <= B*X)
        require((2**(2*u))**D == X)
        require(1+16*X*2**(2*u) < (40*X)*(40*X+1))
# Permitting k to reach the prime labels makes the naive sum overcount.
Q = 2*3*5*7*11*13
marks = [Q-k*p for p in (11,13) for k in range(1,14)]
require(len(marks)-len(set(marks)) == 1)
require(sum(Fraction(1,Q+1-m) for m in marks)
        - sum(Fraction(1,Q+1-m) for m in set(marks)) == Fraction(1,144))
print(count, "exact greedy rejections and collision control passed")
