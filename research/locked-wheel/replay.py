"""Exact actual-greedy replay for the smooth locked-wheel obstruction.

Large endpoints are represented exactly as 6**e by modular arithmetic.
A shared prime at distinct offsets <= A necessarily divides their gap <= A.
No factoring of enormous marks or probabilistic primality tests is needed.
"""
from fractions import Fraction
from math import factorial, gcd, isqrt, lcm, prod


def need(ok, *ctx):
    if not ok:
        raise AssertionError(ctx)


def primes(A):
    return [q for q in range(2, A+1)
            if all(q % d for d in range(2, isqrt(q)+1))]


def scan_gcd(e, A):
    residues = {d: pow(6, e, d) for d in range(1, A+1)}
    selected = [0]
    for a in range(1, A+1):
        if all(gcd(residues[a-b]-a, a-b) == 1 for b in selected):
            selected.append(a)
    return selected


def scan_events(e, A, ps):
    r = {q: pow(6, e, q) for q in ps}
    used = {q: 0 for q in ps if r[q] == 0}
    selected = [0]
    for a in range(1, A+1):
        hits = [q for q in ps if a % q == r[q]]
        if not any(q in used for q in hits):
            selected.append(a)
            used.update((q, a) for q in hits)
    return selected, used, r


def smooth23(m):
    for q in (2, 3):
        while m % q == 0:
            m //= q
    return m == 1


def check(e, A, direct=False):
    need(e >= A**3, "height", A)
    ps = primes(A)
    sel, owners, r = scan_events(e, A, ps)
    need(sel == scan_gcd(e, A), "exact dual scan", A)
    need(sel[1] == 1 and all(r[q] == 1 for q in ps if q > 3),
         "lock", A)
    need(all(smooth23(a-1) for a in sel[2:]), "smooth", A, sel)
    # Stronger exact pattern is computational only here.
    expected = [0, 1] + [a for a in range(2, A+1)
                         if gcd(a, 6) == 1 and smooth23(a-1)]
    need(sel == expected, "exact pattern", A)
    if direct:
        n = 6**e
        actual = [0]
        for a in range(1, A+1):
            if all(gcd(n-a, n-b) == 1 for b in actual):
                actual.append(a)
        need(actual == sel, "full integer gcd", A)
    witness = [p for p in ps if p >= 5 and p % 3 == 2 and 1+2*p <= A]
    targets = [1+2*p for p in witness]
    for p, a in zip(witness, targets):
        need(a > 9 and a not in sel and owners[p] == 1, "owner", A, a, p)
        need(all(a % q != r[q] for q in ps if 4*q <= a), "rough", A, a)
        need(r[p] == a % p, "witness", A, a)
    need(all(b-a >= 12 for a,b in zip(targets, targets[1:])), "wheel")
    need(pow(6, e, prod(witness)) == 1, "product", A)
    for p in ps:
        a = 1+2*p
        if p >= 7 and p % 3 == 1 and a <= A:
            need(3*4 <= a and a % 3 == r[3], "wrong residue", A, a)
    weight = sum((Fraction(1,a) for a in sel[1:]), Fraction())
    billed = sum((Fraction(1,a) for a in targets), Fraction())
    need(weight <= 4, "weight", A, weight)
    print(f"A={A:4d} selected={len(sel)-1:3d} rejected_targets={len(targets):3d} "
          f"selected_weight={float(weight):.9f} owner_bill={float(billed):.9f}")


if __name__ == "__main__":
    # Direct integer replay: use an equivalent positive multiple of
    # the least common multiple of the Fermat periods.
    for A in (11, 17, 23):
        period = lcm(*(q-1 for q in primes(A) if q > 3))
        e = period * (A**3 // period + 1)
        check(e, A, direct=True)
    # Exactly the factorial exponent in the written construction, H=0.
    for A in (11, 23, 101, 501, 1001, 2001):
        e = factorial(A)*(A**3+A**2+A+1)
        check(e, A)
    # Perturbing the exponent destroys the simultaneous lock at q=7.
    e = factorial(11)*(11**3+11**2+11+1)
    need(pow(6, e, 7) == 1 and pow(6, e+1, 7) != 1, "perturbation")
    print("PASS: exact strict anchored scans, wheel, product, boundaries")
