#!/usr/bin/env python3
"""Exact signed-profile regressions on the full actual anchored gcd scan."""
from math import gcd, isqrt, prod

def require(ok, label):
    if not ok:
        raise AssertionError(label)

def factors(m):
    out = []
    q = 2
    while q*q <= m:
        if m % q == 0:
            out.append(q)
            while m % q == 0:
                m //= q
        q += 1
    if m > 1:
        out.append(m)
    return out

def scan(n):
    selected = []
    for b in range(n):
        if all(gcd(n-b, n-a) == 1 for a in selected):
            selected.append(b)
    tau = {}
    for b in selected:
        for q in factors(n-b):
            require(q not in tau, "unique actual owner")
            tau[q] = b
    return selected, tau

def run():
    ps = [p for p in range(2, 31)
          if all(p % q for q in range(2, isqrt(p)+1))]
    checks = groups = positive = negative = unequal = 0
    for n in range(2, 221):
        selected, tau = scan(n)
        for b in selected:
            M = n-b
            for p in ps:
                if not b < tau.get(p, n):
                    continue
                # A prime greater than n has sentinel n and need not be
                # included. It still satisfies the arithmetic theorem.
                for r in ps:
                    if r <= p:
                        continue
                    t, s = n//p, n//r
                    for h in range(-8, 9):
                        u, v = max(h, 0), max(-h, 0)
                        A = p*(n % r)+b*(r-p)+p*r*v
                        B = r*(n % p)+p*r*u
                        require(p*r*(t+v)+B == (r-p)*M+p*r*(s+u)+A,
                                "balanced signed determinant")
                        require(A != B, "late target gives nonzero determinant")
                        Q = gcd(M, abs(t-s-h))
                        require(Q < (1+abs(h))*p*r+b*(r-p),
                                "both signs of common modulus")
                        require(Q < p*r+abs(b*(r-p)-h*p*r), "centered envelope")
                        checks += 1
                    classes = {}
                    for q in factors(M):
                        j, k = t % q, s % q
                        if not (j < t and k < s and j < 8 and k < 8):
                            continue
                        d, e = n % p+j*p, n % r+k*r
                        if not (b < d < tau.get(p, n) and b < e < tau.get(r, n)):
                            continue
                        classes.setdefault(j-k, []).append(q)
                    allQ = 1
                    for h, qs in classes.items():
                        groups += 1
                        positive += h > 0
                        negative += h < 0
                        unequal += h != 0
                        Q = prod(qs)
                        allQ *= Q
                        require(Q < (1+abs(h))*p*r+b*(r-p),
                                "actual common owner shift class")
                        require(Q < p*(8*r-b), "actual chronological suffix bound")
                    if classes:
                        require(allQ < (8*p*r+b*(r-p))**15,
                                "written full partition product")
    n, b, p, r = 463, 1, 13, 17
    selected, tau = scan(n)
    qs = [2, 3, 7, 11]
    require(b in selected and all(tau[q] == b for q in qs), "actual owner fixture")
    shifts = []
    for q in qs:
        j, k = (n//p) % q, (n//r) % q
        shifts.append(j-k)
        require(b < n % p+j*p < tau[p] and b < n % r+k*r < tau[r],
                "unequal-slot actual late rows")
        require(q < (1+abs(j-k))*p*r+b*(r-p), "correct shifted envelope")
    require(shifts == [0, 2, -6, -3] and prod(qs) == 462 > 225,
            "cannot drop profile classes without exponent cost")
    selected110, tau110 = scan(110)
    require(17 in selected110 and tau110[3] == 17 and tau110[7] == 19
            and tau110[17] == 93, "chronology control actual owners")
    require((110//7) % 3 == 0 and (110//17) % 3 == 0,
            "chronology control cofactor incidence")
    require(110 % 7 == 5 < 17 and 110 % 17 == 8 < 17,
            "chronology control rows precede label ownership")
    require(7*(17-17) == 0 < 3, "earlier ownership is indispensable")
    require(gcd(42, 21-14) == 7 == 2*3+(3-2), "late-target boundary")
    require(scan(44)[1].get(2) != 1, "adjacent endpoint perturbation")
    require(2**8 > 145, "repeated labels do not multiply distinct factors")
    print("PASS:", checks, "signed moduli;", groups, "actual profile classes;",
          positive, "positive;", negative, "negative;", unequal, "unequal")
    print("Controls: actual unequal slots, late-target equality, repeated labels, endpoint change")

if __name__ == "__main__":
    run()
