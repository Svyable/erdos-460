"""Independent finite boundary tests for the two-step loss."""
from math import factorial, gcd


def require(ok):
    if not ok:
        raise ValueError("loss check failed")


def scan(n, zero):
    chosen = [n] if zero else []
    for m in range(n - 1, 0, -1):
        if all(gcd(m, v) == 1 for v in chosen):
            chosen.append(m)
    return set(chosen)


def rough(m, d):
    return all(m % i for i in range(2, d + 1))


for q in (6, 12, 24, 60, 120, 360, factorial(6)):
    for b in (False, True):
        early = scan(q - 1, b)
        late = scan(q + 1, b)
        require({q, q - 1} <= late)
        for p in range(2, q):
            if q % p:
                break
            m = q - p
            require(m not in late)
            if rough(p, p - 1):
                require(rough(m, p - 1) and m in early)
                require(not rough(m, p) and not rough(m, p + 1))

# Dropping divisibility really can enable the candidate at final age 4.
require(7 in scan(11, True))
print("two-step scan and divisibility control passed")
