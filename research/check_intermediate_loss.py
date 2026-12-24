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

from fractions import Fraction

# Enumerate every mark on the rail by its multiplier, without using the
# quotient-injectivity proof. Include overlapping prime labels.
checked = 0
for n in [*range(2, 201), 2**16, 2**16 + 1, 2**16 - 1, 3 * 65537, 100 * 65537 + 3, 127 * 65537 + 4]:
    H = (n - 1).bit_length()
    limit = H * (H + 1)**2
    marks = set()
    for r in range((n - 1) // limit):
        v = n - r
        factors = []
        j = 2
        while j*j <= v:
            if v % j == 0:
                factors.append(j)
                while v % j == 0:
                    v //= j
            j += 1
        if v > 1:
            factors.append(v)
        for p in factors:
            if p < limit * (r + 1):
                continue
            ds = range(r + p, n, p)
            require(sum(Fraction(1, d) for d in ds) <= Fraction(H + 1, p))
            marks.update(ds)
            checked += len(ds)
    require(sum(Fraction(1, d) for d in marks) <= 1)
require(checked > 200)
# Without p <= d, n=102, p=101, m=101, d=1 violates progression_cost.
require(101 % 101 == 0 and Fraction(1, 102-101) > Fraction(7 + 1, 101))
print("all-multiple incidences", checked, "and diagonal control passed")

# Removing the large-prime hypothesis breaks the charge. The mark n-1
# alone is allowed to pay for every later even mark via the prime two.
from itertools import islice
n = 65537
require((n - 1) % 2 == 0)
require(sum(Fraction(1, d) for d in islice(range(3, n, 2), 1024)) > 3)

# A genuine row from A, below the earlier H(H+1)^2 threshold.
p = 1009
t = 40*p
n = t + 2
H = (n - 1).bit_length()
require(rough(p, p-1) and H*(H+1)*2 <= p < H*(H+1)**2*3)
require(sum(Fraction(1, n-m) for m in range(p, t, p)) <= Fraction(1, 2))
print("actual-row checks passed")

# A real chain of depth two. The middle mark is a child and a parent.
from math import isqrt
p, q = 4099, 16777259
require(all(x % j for x in (p, q) for j in range(2, isqrt(x) + 1)))
n = 1 + p + p*q
H = (n - 1).bit_length()
ages = (1, 1+p, 1+p+2*q)
for a, d, label in zip(ages, ages[1:], (p, q)):
    require((n-a) % label == (n-d) % label == 0)
    require(2*H*(H+1)*a <= label <= d < n)
require(gcd(n-ages[0], n-ages[2]) == 1)
print("two-link check passed at", n)
