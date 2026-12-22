"""Finite boundary controls for the lifting and empty-block arguments."""
from math import isqrt, prod


def least(m):
    return next((p for p in range(2, isqrt(m) + 1) if m % p == 0), m)


def primorial(z):
    return prod(p for p in range(2, z+1) if least(p) == p)


def require(ok):
    if not ok:
        raise ValueError("boundary check failed")


lifts = gaps = controls = intervals = 0
for z in range(2, 18):
    P = primorial(z)
    for r in range(3, min(P, 200)):
        for a in range(1, min(r-1, 10)):
            p = least(r-a)
            if p <= z:
                for k in (1, 2, 13):
                    require(least(r+k*P-a) == p)
                    lifts += 1
for z in range(5, 18):
    for d in range(1, z):
        N = d * primorial(z)
        require(N > z+1 and N+d < 8**z)
        for h in range(d):
            for a in range(d+1, z+1):
                require(least(N+h-a) <= a)
                gaps += 1
        # Extending the block by one endpoint fails at the very first offset.
        require(least(N+d-(d+1)) > d+1)
        controls += 1
for P in range(1, 33):
    for x in range(2*P+1):
        for H in (P, P+1, 2*P-1, 2*P, 3*P+1):
            image = {(n % P, (n-x)//P) for n in range(x, x+H)}
            require(len(image) == H and P*(H//P+1) <= 2*H)
            intervals += 1
print(f"{lifts} lifts, {gaps} blocked offsets, {controls} rejected extensions, {intervals} intervals")
