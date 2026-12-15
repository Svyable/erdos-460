#!/usr/bin/env python3
"""Independent same-endpoint gcd scan for shifted shared-owner profiles.
The scan constructs the full strict anchored greedy history directly, never
by the Lean acquisition definitions. Assertions use explicit failures so -O
retains every check. This is a finite falsifier harness, not an asymptotic test.
"""
from collections import defaultdict
from math import gcd, prod
import json

def require(condition, context):
    if not condition:
        raise AssertionError(context)

def factors(n):
    answer = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            answer.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        answer.append(n)
    return answer

def history(n):
    chosen = []
    owner = {}
    for b in range(n):
        if all(gcd(n-b, n-a) == 1 for a in chosen):
            chosen.append(b)
            for q in factors(n-b):
                require(q not in owner, ("duplicate acquisition", n, b, q))
                owner[q] = b
    return chosen, owner

def profile(n, b, p, r, rows):
    """rows contains (distinct label, slot for p, slot for r), one shift."""
    require(p < r and (n-b) % p != 0, ("late hypothesis", n,b,p,r))
    require(len({q for q,_,_ in rows}) == len(rows), ("duplicate labels", rows))
    shifts = {i-j for _,i,j in rows}
    require(len(shifts) == 1, ("mixed shifts", rows))
    shift = next(iter(shifts))
    i0, j0 = max(shift, 0), max(-shift, 0)
    for q,i,j in rows:
        require((n-b) % q == 0 and (n//p-i) % q == 0
                and (n//r-j) % q == 0, ("incidence",n,b,p,r,q,i,j))
        require(i0+j == j0+i, ("common shift",rows))
    Q = prod(q for q,_,_ in rows)
    t, s = n//p, n//r
    forward, backward = max(t+j0-s-i0,0), max(s+i0-t-j0,0)
    require((n-b) % Q == 0 and forward % Q == 0 and backward % Q == 0,
            ("lifted modulus",n,b,p,r,rows,Q))
    determinant = p*(n%r) - r*(n%p) + b*(r-p) - p*r*shift
    envelope = (abs(shift)+1)*p*r + b*(r-p)
    require(determinant != 0, ("vanishing determinant",n,b,p,r,shift))
    require(determinant % Q == 0 and Q < envelope,
            ("shifted product",n,b,p,r,rows,Q,determinant,envelope))
    return shift, Q, envelope

counts = dict(endpoints=0, profiles=0, shifted_profiles=0,
              multi_label_profiles=0, shifted_multi_label_profiles=0,
              dyadic_profiles=0)
example = None
for n in range(2, 601):
    chosen, owner = history(n)
    counts["endpoints"] += 1
    primes = [p for p in range(2, min(n, 80)+1) if factors(p) == [p]]
    for b in chosen:
        if b == 0 or n-b == 1:
            continue
        labels = factors(n-b)
        for J in (2,3,4,7):
            targets = []
            for p in primes:
                if owner.get(p,n) <= b:
                    continue
                t = n//p
                hits = {}
                for q in labels:
                    i = t % q
                    if i < min(J,t) and b < n%p+i*p:
                        hits[q] = i
                if hits:
                    targets.append((p,hits))
            for at,(p,hp) in enumerate(targets):
                for r,hr in targets[at+1:]:
                    groups = defaultdict(list)
                    for q in hp.keys() & hr.keys():
                        groups[hp[q]-hr[q]].append((q,hp[q],hr[q]))
                    for rows in groups.values():
                        shift,Q,envelope = profile(n,b,p,r,rows)
                        counts["profiles"] += 1
                        counts["shifted_profiles"] += shift != 0
                        counts["multi_label_profiles"] += len(rows)>1
                        counts["shifted_multi_label_profiles"] += shift != 0 and len(rows)>1
                        if shift != 0 and len(rows)>1 and example is None:
                            example = dict(n=n,b=b,p=p,r=r,J=J,rows=rows,Q=Q,envelope=envelope)
                        P = r//2 if r%2 == 0 else r//2+1
                        if P < p and r <= 2*P and b <= 2*J*P:
                            require(Q < 6*J*P*P, ("dyadic",n,b,p,r,J,P,rows))
                            counts["dyadic_profiles"] += 1

# Actual delayed rows exercise forward, reverse and zero quotient gaps.
chosen61, owner61 = history(61)
require(owner61[11] == 50 and owner61[13] == 48 and owner61[2] == 1,
        "shift orientation actual history")
for rows61 in ([(2,3,0)], [(2,1,2)], [(2,1,0),(3,2,1)]):
    profile(61,1,11,13,rows61)
    for q,i,j in rows61:
        require(1 < 61%11+i*11 < owner61[11] and
                1 < 61%13+j*13 < owner61[13], "both targets strictly late")

# A genuine strict anchored history falsifies pooling different shifts under
# the old equal-slot envelope. Each label is a real earlier blocker.
chosen, owner = history(463)
mixed = [(2,1,1),(3,2,0),(7,0,6),(11,2,5)]
require(1 in chosen and all(owner[q] == 1 for q,_,_ in mixed), "mixed actual owner")
require(owner[13] > 1 and owner[17] > 1, "mixed late targets")
for q,i,j in mixed:
    profile(463,1,13,17,[(q,i,j)])
require(prod(q for q,_,_ in mixed) == 462 and 13*17+1*(17-13) == 225,
        "mixed falsifier values")
require(462 > 225, "mixed falsifier strict")

# Even the length-J cap is invalid if different shifts are pooled.
chosen2311, owner2311 = history(2311)
mixed2311 = [(2,1,1),(3,0,0),(5,2,0),(7,2,2),(11,1,3)]
require(owner2311[13] == 62 and owner2311[17] == 84 and
        all(owner2311[q] == 1 for q,_,_ in mixed2311), "length-J actual owner")
groups2311 = defaultdict(list)
for q,i,j in mixed2311:
    require(i < 4 and j < 4 and 1 < 2311%13+i*13 < owner2311[13] and
            1 < 2311%17+j*17 < owner2311[17], "length-J strictly late rows")
    groups2311[i-j].append((q,i,j))
for rows2311 in groups2311.values():
    profile(2311,1,13,17,rows2311)
require(prod(q for q,_,_ in mixed2311) == 2310 and 4*13*17+(17-13) == 888 and
        2310 > 888, "length-J mixed-shift falsifier")

# Removing target lateness permits exact zero determinant; strict bound fails.
require(2*(43%3) - 3*(43%2) + (3-2) == 0, "late deletion zero")
require((43-1) % 7 == 0 and (43//2) % 7 == 0 and (43//3) % 7 == 0,
        "late deletion common modulus")
# Repeating a label cannot be treated as distinct prime-product divisibility.
require(462 % 4 != 0 and 462 % 2 == 0, "repeated-label falsifier")
require(all(counts[k] > 0 for k in counts), ("vacuous test", counts))
print(json.dumps({"status":"PASS","counts":counts,"first_shifted_multi_label":example,
                  "mixed_profile_falsifier":{"n":463,"owner":1,"Q":462,"old_cap":225},
                  "controls":["forward/reverse/zero actual gaps","mixed shifts","length-J mixed shifts","late-target deletion","repeated label"]},
                 sort_keys=True))
