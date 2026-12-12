#!/usr/bin/env python3
"""Independent finite regression for all three Erdős #460 lanes.
Asymptotic divergence is NOT claimed. Strict anchored a<n.
"""
from math import gcd, isqrt
from fractions import Fraction

if not __debug__:
    raise RuntimeError('Assertions disabled; run without python -O')


def primes_upto(limit):
    table = bytearray(b'\x01') * (limit + 1)
    table[0:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if table[p]:
            table[p*p:limit+1:p] = b'\x00' * ((limit - p*p)//p + 1)
    return [i for i in range(2, limit + 1) if table[i]]


def prime_factors(t):
    factors = []
    for p in range(2, isqrt(t)+1):
        if t % p == 0:
            factors.append(p)
            while t % p == 0:
                t //= p
    if t > 1:
        factors.append(t)
    return factors


def anchored(n):
    used = [0]
    for b in range(1,n):
        if all(gcd(n-b,n-c) == 1 for c in used):
            used.append(b)
    return used


def primes_product(D, primes):
    prod = 1
    for p in primes:
        if p > D: break
        prod *= p
    return prod


def scaled(D, used):
    return sum(D//b for b in used if b)


def check_prefix_rigidity():
    primes = primes_upto(401)
    total = first = rational = square = 0
    for n in range(2, 301):
        used = set(anchored(n))
        assert 1 in used
        missing = next((p for p in primes if p < n and n%p), None)
        if missing is not None:
            assert missing in used, (n,missing,used)
            first += 1
        weight = sum((Fraction(1,b) for b in used if b),Fraction(0))
        for D in range(2,n):
            prefix_only_one = not any(2 <= b <= D for b in used)
            P = primes_product(D,primes)
            assert prefix_only_one == (n % P == 0), (n,D,used,P)
            total += 1
            if n < P:
                assert scaled(D,used) >= D+1
                assert D*weight >= D+1
                rational += 1
                if D*D < n:
                    assert any(2 <= b <= D for b in used), (n,D,used)
                    square += 1
    # Boundary falsifier: the D<n condition cannot simply be omitted.
    assert anchored(2) == [0,1]
    assert primes_product(3,primes) == 6
    assert 2 % primes_product(3,primes) != 0
    print(f'PREFIX PASS: {total} rigidity equivalences, {first} first-missing primes, {rational} exact rational height bounds, {square} square-cutoff escapes; D>=n boundary checked')
    return total


def check_owner_spacing():
    total = columns = grouped = 0
    for n in list(range(13,155)) + [210,420,954,2310]:
        selected = anchored(n)
        S = set(selected)
        # Each accepted translate owns its prime resources uniquely.
        all_p = set()
        local_groups = []
        for b in selected:
            factors = prime_factors(n-b)
            assert all(p not in all_p for p in factors), (n,b,factors)
            all_p.update(factors)
            assert gcd(*factors[:2]) == 1 if len(factors) >= 2 else True
            prod = 1
            for p in factors: prod *= p
            assert (n-b) % prod == 0 and prod <= n-b
            local_groups.append((b,factors))
        global_prod = 1
        total_count = 0
        for b,fs in local_groups:
            for p in fs: global_prod *= p
            total_count += len(fs)
        translated_prod = 1
        for b in selected: translated_prod *= n-b
        assert global_prod <= translated_prod <= n**len(selected)
        assert 2**total_count <= n**len(selected)
        grouped += 1
        for b,fs in local_groups:
            if b >= n-2: continue
            D = min(n-1,b+260)
            for Q in (3,7,19):
                R = 1
                while Q**R <= n:
                    R+=1
                resources = [(p,[d for d in range(b+1,D+1)
                         if d%2==1 and (n-d)%p==0]) for p in fs
                         if p >= Q and gcd(2,p)==1]
                mass = 0
                for p,hits in resources:
                    assert (n-b)%p==0 and p>=Q
                    assert all(d not in S for d in hits)
                    assert all(hits[i+1]-hits[i] >= 2*p
                               for i in range(len(hits)-1))
                    assert 2*p*max(0,len(hits)-1) <= D-b
                    mass += len(hits)
                    columns += 1
                assert len(resources) < R, (n,b,Q,R,len(resources))
                assert mass <= (R-1)*(1+(D-b)//(2*Q)),(n,b,Q,R,mass)
                total += 1
    # Two distinct primes of one actual 19-primorial owner.
    n,b = 9699690,31
    assert (n-b)%(29*59)==0 and (n-89)%29==0 and (n-149)%59==0
    print(f'OWNER PASS: {grouped} actual owner partitions, {total} aggregate spacing×height budgets, {columns} owner-prime columns, n=19# two-resource arithmetic')
    return total


def check_crt_adversary():
    # Sparse synthetic groups satisfy exact *local* factor budgets.
    n=13
    groups=[(1,[2,3]),(3,[5])]
    p_product=1
    for b,ps in groups:
        local_prod=1
        for p in ps:
            assert (n-b)%p == 0
            local_prod*=p
            p_product*=p
        assert local_prod<=n-b
    assert p_product==30>n
    assert 3 not in anchored(n) and 1 in anchored(n)
    # The nominal endpoint is uniquely encoded by the CRT residues
    # among m<30 with m>=all synthetic owner offsets.
    residues={2:1,3:1,5:3}
    solutions=[m for m in range(3,30)
               if all((m-a)%p==0 for p,a in residues.items())]
    assert solutions==[13], solutions
    # The failure of 'fresh prime => accept' recurs infinitely.
    for k in range(180):
        n=10*k+13
        used=[0]
        for b in range(1,4):
            if all(gcd(n-b,n-c)==1 for c in used):
                used.append(b)
        assert used==[0,1,2]
        assert (n-3)%5==0
        assert all((n-c)%5 for c in (0,1,2))
    print('CRT FALSIFIER PASS: n=13 local height+CRT uniqueness yet fake owner 3; 180 infinite-family samples n=10k+13')


if __name__=='__main__':
    a=check_prefix_rigidity()
    b=check_owner_spacing()
    check_crt_adversary()
    print(f'ALL PASS: {a+b} prefix/owner tests plus exact CRT boundary cases')
