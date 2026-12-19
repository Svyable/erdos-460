"""Exact finite controls for the forward and backward probe rules."""
from math import isqrt, prod

PRIMES = tuple(p for p in range(2, 151)
               if all(p % j for j in range(2, isqrt(p) + 1)))


def rough(m, d):
    return all(m % q for q in PRIMES if q <= d)


def check():
    forward = backward = defect = repair = 0
    for y in range(3, 101):
        P = prod(p for p in PRIMES if p <= y)
        for h in range(2, y):
            for d in range(1, y + 1):
                expected = (d < h and rough(h - d, d)) or d == h + 1
                if rough(P + h - d, d) != expected:
                    raise ValueError(("forward", y, h, d))
                forward += 1
                if d >= 2 and d + h <= y and d*d >= d + h:
                    if rough(P - h - d, d) != (d + h in PRIMES):
                        raise ValueError(("backward", y, h, d))
                    backward += 1
    for P in range(3, 401):
        for p in PRIMES:
            if p >= P:
                break
            for d in range(1, p):
                defect_free = all((P-p) % q for q in PRIMES
                                  if q <= d and P % q)
                if rough(P-p, d) != defect_free:
                    raise ValueError(("defect", P, p, d))
                defect += 1
    for P in range(3, 251):
        for d in range(1, 41):
            a = prod(q for q in PRIMES if q <= d and P % q)
            if a == 1:
                continue  # Test genuine complementary multipliers only.
            for p in PRIMES:
                if p > d and a*p < P:
                    if not rough(P-a*p, d):
                        raise ValueError(("complement", P, p, d))
                    repair += 1
    if rough(105-7, 4) or not rough(105-2*7, 4) or repair == 0:
        raise ValueError("missing-two negative/positive control failed")
    print(f"forward={forward} backward={backward} defect={defect} repair={repair}")


if __name__ == "__main__":
    check()
