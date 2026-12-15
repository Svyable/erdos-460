#!/usr/bin/env python3
"""Exact arithmetic and independent greedy controls for owner profiles."""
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

def is_prime(p):
    return p > 1 and all(p % q for q in range(2, isqrt(p)+1))

def scan(n):
    # Direct gcd rule, including the zero anchor.
    selected = []
    for b in range(n):
        if all(gcd(n-b, n-a) == 1 for a in selected):
            selected.append(b)
    owners = {}
    for b in selected:
        for q in factors(n-b):
            require(q not in owners, "actual owner uniqueness")
            owners[q] = b
    return selected, owners

def run():
    modulus_checks = 0
    profiles = 0
    multi_profiles = 0
    for n in range(2, 401):
        selected, tau = scan(n)
        ps = [p for p in range(2, min(n, 81)) if is_prime(p)]
        for b in selected:
            M = n-b
            qs = factors(M)
            for i, p in enumerate(ps):
                if not b < tau[p]:
                    continue
                require(M % p != 0, "late target freshness")
                for r in ps[i+1:]:
                    t, s = n//p, n//r
                    A = p*(n % r)+b*(r-p)
                    B = r*(n % p)
                    bound = p*r+b*(r-p)
                    require(p*r*(t-s)+B == (r-p)*M+A,
                            "balanced determinant")
                    require(A != B, "nonzero determinant")
                    Q = gcd(M, t-s)
                    require(Q < bound, "common modulus envelope")
                    modulus_checks += 1
                    shared = [q for q in qs if t % q == s % q and s % q < s]
                    if shared:
                        profiles += 1
                        multi_profiles += len(shared) > 1
                        Qp = prod(shared)
                        require(M % Qp == 0 and (t-s) % Qp == 0,
                                "distinct label product transport")
                        require(Qp < bound, "actual shared-profile cap")
                        require(min(shared)**len(shared) <= Qp, "power cap")

    # A genuine two-label, two-target collision, with all four rows
    # still earlier than the actual target acquisition times.
    n, b, p, r = 43, 1, 11, 13
    selected, tau = scan(n)
    require(b in selected and [tau[q] for q in (2,3)] == [b,b],
            "positive actual owner")
    for q, j in ((2,1), (3,0)):
        for target in (p,r):
            d = n % target+j*target
            require(b < d < tau[target], "positive late slot")
            require((n//target-j) % q == 0, "positive cofactor")
    require(prod((2,3)) == 6 < 145, "positive product bound")

    # Keep real owners, positive cofactors and late rows, but permit
    # a different slot profile for the second target.
    n,b,p,r = 463,1,13,17
    selected,tau = scan(n)
    qs = (2,3,7,11)
    jp = [n//p % q for q in qs]
    jr = [n//r % q for q in qs]
    require(jp == [1,2,0,2] and jr == [1,0,6,5],
            "different profile fixture")
    for q,j,k in zip(qs,jp,jr):
        require(tau[q] == b, "falsifier actual shared owner")
        for target,slot in ((p,j),(r,k)):
            d = n % target+slot*target
            require(0 <= slot < n//target and b < d < tau[target],
                    "falsifier preserves positive late rows")
            require((n//target-slot) % q == 0, "falsifier cofactor")
    require(prod(qs) == 462 >= p*r+b*(r-p) == 225,
            "equal slots cannot be removed")

    # Exact boundary when p is already owned: strict inequality fails.
    require(gcd(43-1,43//2-43//3) == 2*3+(3-2) == 7,
            "late-target boundary")
    require(scan(43)[1][2] == 1, "target already acquired")
    # Repeating a prime cannot be used to increase the actual modulus.
    require(2**8 == 256 > 145, "distinct-label boundary")
    # Adjacent endpoint perturbation destroys the prescribed owner bundle.
    require(scan(44)[1].get(2) != 1 and scan(44)[1].get(3) != 1,
            "endpoint perturbation")
    print("PASS:", modulus_checks, "actual common-modulus checks;",
          profiles, "shared profiles;", multi_profiles,
          "multiple-label profiles; positive, equal-slot, late-target,"
          " repeated-label and endpoint-perturbation controls")

if __name__ == "__main__":
    run()
