#!/usr/bin/env python3
"""Exact shifted owner-profile controls; no asymptotic inference."""
from collections import defaultdict
from math import gcd, isqrt, prod

def require(ok, message):
    if not ok:
        raise AssertionError(message)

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
    # Independent definitions: direct gcd and activation of prime labels.
    selected = []
    for b in range(n):
        if all(gcd(n-b, n-a) == 1 for a in selected):
            selected.append(b)
    via_factors, tau = [], {}
    for b in range(n):
        qs = factors(n-b)
        if all(q not in tau for q in qs):
            via_factors.append(b)
            for q in qs:
                tau[q] = b
    require(selected == via_factors, ('gcd/factor scan', n))
    expected = {q: b for b in selected for q in factors(n-b)}
    require(tau == expected, ('owner ledger', n))
    return selected, tau

def check_class(n, b, p, r, delta, labels):
    Q = prod(labels)
    D = n//p - n//r
    E = p*(n % r) - r*(n % p) + b*(r-p) - p*r*delta
    bound = p*r*(abs(delta)+1) + b*(r-p)
    require(len(labels) == len(set(labels)), 'distinct label premise')
    require((n-b) % Q == 0 and (D-delta) % Q == 0,
            ('product transport', n,b,p,r,delta,labels))
    require(E != 0 and E % Q == 0 and Q <= abs(E) < bound,
            ('shifted determinant', n,b,p,r,delta,labels))

def run():
    counts = dict(endpoints=0, moduli=0, profiles=0, classes=0,
                  positive_shifts=0, negative_shifts=0, multiple_labels=0)
    ps = [p for p in range(2,48)
          if all(p % q for q in range(2,isqrt(p)+1))]
    for n in range(2,251):
        selected,tau = scan(n)
        counts['endpoints'] += 1
        primes = [p for p in ps if p < n]
        for b in selected:
            M,labels = n-b,factors(n-b)
            for i,p in enumerate(primes):
                if not b < tau[p]:
                    continue
                require(M % p != 0, 'late target not in owner mark')
                for r in primes[i+1:]:
                    D = n//p-n//r
                    E0 = p*(n % r)-r*(n % p)+b*(r-p)
                    for delta in range(-7,8):
                        Q = gcd(M,abs(D-delta))
                        E = E0-p*r*delta
                        bound = p*r*(abs(delta)+1)+b*(r-p)
                        require(E != 0 and E % Q == 0 and
                                Q <= abs(E) < bound,
                                ('generic common modulus',n,b,p,r,delta))
                        # Two directed Nat gaps, without assuming quotient order.
                        u,v = max(delta,0),max(-delta,0)
                        a,c = n//p+v,n//r+u
                        require(max(a-c,0) % Q == 0 and
                                max(c-a,0) % Q == 0,
                                'both directed gaps')
                        counts['moduli'] += 1
                    for J in (1,2,4,7):
                        groups = defaultdict(list)
                        for q in labels:
                            j,k = n//p % q,n//r % q
                            dp,dr = n % p+j*p,n % r+k*r
                            if j >= J or k >= J or j >= n//p or k >= n//r:
                                continue
                            if not (b < dp < tau[p] and b < dr < tau[r]):
                                continue
                            require(tau[q] == b, 'actual shared owner')
                            groups[j-k].append(q)
                        counts['profiles'] += bool(groups)
                        for delta,qs in groups.items():
                            check_class(n,b,p,r,delta,qs)
                            counts['classes'] += 1
                            counts['positive_shifts'] += delta > 0
                            counts['negative_shifts'] += delta < 0
                            counts['multiple_labels'] += len(qs) > 1

    # Coherent unequal slots: old zero-shift bound fails on actual late rows.
    n,b,p,r = 465,28,13,17
    selected,tau = scan(n)
    require(b in selected and tau[p] == 296 and tau[r] == 176,
            'actual fixed-shift fixture')
    for q,j,k in ((19,16,8),(23,12,4)):
        require(tau[q] == b and j-k == 8 and q > 17,
                'coherent large-label profile')
        for target,slot in ((p,j),(r,k)):
            d = n % target+slot*target
            require(b < d < tau[target] and slot < n//target,
                    'strict positive late row')
            require((n//target-slot) % q == 0,'cofactor incidence')
    require(437 > 333 == p*r+b*(r-p),'old bound falsifier')
    check_class(n,b,p,r,8,[19,23])
    require(abs(p*(n % r)-r*(n % p)+b*(r-p)-p*r*8) == 1748,
            'exact determinant')

    # A nonzero negative-shift class with two labels and genuine late rows.
    n,b,p,r = 401,1,11,53
    selected,tau = scan(n)
    for q,j,k in ((2,0,1),(5,1,2)):
        require(tau[q] == b and j-k == -1, 'negative profile')
        require(b < n%p+j*p < tau[p] and b < n%r+k*r < tau[r],
                'negative profile late rows')
    check_class(n,b,p,r,-1,[2,5])

    # Removing lateness allows a zero determinant and breaks the strict bound.
    require(scan(43)[1][2] == 1 and
            gcd(42,43//2-43//3) == 7 == 2*3+(3-2),
            'late-target boundary')
    # Repeated labels are not independent factors of the owner mark.
    require(2**8 == 256 > 145 and 42 % (2**8) != 0,
            'duplicate-label falsifier')
    require(scan(466)[1].get(19) != 28 or scan(466)[1].get(23) != 28,
            'endpoint perturbation')
    require(scan(6)[0] == [0,1,5], 'strict anchored boundary')
    print('PASS', counts,
          'fixed positive/negative shift; old-envelope, late-target,',
          'duplicate, endpoint and strict-anchor controls')

if __name__ == '__main__':
    run()
