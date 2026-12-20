"""Independent finite cross-check of the equations, without Lean definitions."""
from itertools import combinations
from math import gcd, lcm, prod


def check(n, m, xs):
    hits = [gcd(m, n - a) for a in xs]
    charge = prod(gcd(d, lcm(*(a-b for b in xs if b < a)))
                  for a, d in zip(xs, hits))
    assert prod(hits) == lcm(*hits) * charge
    for i in range(len(xs) + 1):
        u, v = hits[:i], hits[i:]
        left, right = lcm(*u), lcm(*v)
        assert charge == gcd(left, right) * (prod(u)//left) * (prod(v)//right)
    if m == n and 0 in xs and all(n % a == 0 for a in xs if a):
        assert charge == prod(a for a in xs if a)


count = 0
for n in range(1, 11):
    for m in range(1, 13):
        for k in range(n+2):
            for xs in combinations(range(n, -1, -1), k):
                check(n, m, xs)
                count += 1
print(count, "packets checked")
