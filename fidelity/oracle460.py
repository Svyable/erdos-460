"""Independent oracle for Erdos #460, written from the source wording only.

Source (erdosproblems.com/460, FC docstring quoting [Er77c]): a_0 = 0, a_1 = 1, and a_k is
the least integer > a_{k-1} with gcd(n - a_k, n - a_i) = 1 for all 0 <= i < k.
[ErGr80] variant: the test against a_0 is omitted (1 <= i < k).
Sums run over 0 < a_i < n.  Part (ii) keeps a_i with some prime p <= a_i dividing n - a_i.
"""
from fractions import Fraction
from math import gcd
import sys, json

def seq_below(n, zero_test):
    a = [0, 1]           # prescribed a_0, a_1
    k_start = 2
    out = [x for x in a if 0 < x < n]
    cand = 2
    while cand < n:
        tests = a if zero_test else a[1:]
        if all(gcd(n - cand, n - ai) == 1 for ai in tests):
            a.append(cand)
            out.append(cand)
        cand += 1
    return out

def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, int(p**0.5) + 1))

def proper(n, a):
    return any(is_prime(p) and (n - a) % p == 0 for p in range(2, a + 1))

def sums(n, zero_test):
    s = seq_below(n, zero_test)
    tot = sum((Fraction(1, x) for x in s), Fraction(0))
    pr = sum((Fraction(1, x) for x in s if proper(n, x)), Fraction(0))
    return s, tot, pr, tot - pr

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rows = []
    for n in range(0, N + 1):
        for z in (True, False):
            s, t, p, r = sums(n, z)
            rows.append({"n": n, "includeZero": z, "selected": s,
                         "proper": [x for x in s if proper(n, x)],
                         "total": str(t), "proper_sum": str(p), "rough_sum": str(r)})
    json.dump(rows, sys.stdout, indent=0)
