#!/usr/bin/env python3
"""Exact same-hit divisor budgets on genuine anchored Erdős 460 rows.

This checks integer identities and inequalities only. It does not implement
or claim the separate interval-sieve or asymptotic retirement argument.
Explicit exceptions keep all checks enabled under python -O.
"""
from collections import defaultdict
from math import gcd
import argparse


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def factor_table(limit):
    out = [() for _ in range(limit+1)]
    for m in range(2, limit+1):
        x, p, fs = m, 2, []
        while p*p <= x:
            if x % p == 0:
                fs.append(p)
                while x % p == 0:
                    x //= p
            p += 1
        if x > 1:
            fs.append(x)
        out[m] = tuple(fs)
    return out


def actual_history(n, factors):
    by_gcd = [0]
    for a in range(1,n):
        if all(gcd(n-a,n-b) == 1 for b in by_gcd):
            by_gcd.append(a)
    by_primes = [0]
    tau = {p:0 for p in factors[n]}
    for a in range(1,n):
        if not any(p in tau for p in factors[n-a]):
            by_primes.append(a)
            for p in factors[n-a]:
                tau[p] = a
    require(by_gcd == by_primes, ("scan mismatch",n))
    return by_gcd,tau


def bits(m):
    return m.bit_length()-1 if m else 0


def run(limit):
    require(limit >= 73, "limit must include genuine n13 and n73 controls")
    factors = factor_table(limit)
    primes = [p for p in range(2,limit+1) if factors[p] == (p,)]
    group_count = row_count = multi_count = 0
    largest = (0,None)
    controls = {}
    for n in range(2,limit+1):
        selected,tau = actual_history(n,factors)
        D = n*n
        for sep in (1,2,4):
            # Z=sep. A group key is (actual legal label q, exact period k).
            # No ownership injectivity is assumed across different q labels.
            groups = defaultdict(dict)
            for p in primes:
                if p > n:
                    break
                for j in range(n//p):
                    a = n % p + j*p
                    c = n//p-j
                    require(n-a == p*c and a < n, ("hit factor",n,p,j))
                    for q in factors[c]:
                        if q == p or q <= sep or tau[q] == 0 or tau[q] >= a or sep*q >= p:
                            continue
                        require((a-tau[q]) % q == 0, ("owner progression",n,p,j,q))
                        k = (a-tau[q])//q
                        require(k > 0 and a == tau[q]+k*q, ("positive period",n,p,j,q))
                        group = groups[q,k]
                        require(p not in group, ("fixed-hit slot uniqueness",n,sep,q,k,p,j))
                        w = D*bits(p)//p
                        require(p*w <= D*bits(p), ("weight scale",n,p))
                        group[p] = (j,w,a)
                        row_count += 1
            for (q,k),group in groups.items():
                a = tau[q]+k*q
                m = n-a
                require(m > 0, ("strict same translate",n,q,k))
                require(all(m % p == 0 for p in group), ("primary divisors",n,q,k))
                require(sum(bits(p) for p in group) <= bits(m),
                        ("one divisor-bit budget",n,q,k,group))
                left = sep*q*sum(w for _,w,_ in group.values())
                require(left <= D*bits(m) <= D*bits(n),
                        ("fixed-period weighted budget",n,sep,q,k,left,D*bits(m)))
                group_count += 1
                multi_count += len(group) > 1
                if len(group) > largest[0]:
                    largest = (len(group),(n,sep,q,k,tuple(sorted(group))))
                if (n,sep,q,k) in [(13,1,2,1),(73,1,2,1)]:
                    controls[n] = (a,tuple(sorted(group)),tau[q])
        require(selected[0] == 0 and selected[-1] == n-1, ("anchor/unit",n))

    require(controls[13] == (3,(5,),1), ("genuine n13 group",controls.get(13)))
    require(controls[73] == (3,(5,7),1), ("genuine n73 shared-period group",controls.get(73)))
    # Distinctness is essential even using repetitions of one genuine row.
    require(5*2 <= 5*bits(5) and 5*bits(10) < 2*sum([2,2,2,2]),
            "four copies of the n13 primary defeat a Nodup-free bound")
    require(2*1 == 2*bits(2), "generic divisor-budget sharp boundary")
    require(7*sum([]) == 11*bits(1) == 0, "empty/unit divisor boundary")
    print(f"exact anchored histories: {limit-1}; two independent scans agree")
    print(f"actual Legal incidences: {row_count}; fixed-prime/period groups: {group_count}")
    print(f"groups with multiple primary primes: {multi_count}; largest group: {largest}")
    print(f"genuine controls n13 and n73: {controls}")
    print("slot uniqueness, distinct divisor bits, scaled budgets, repetition falsifier: passed")
    print("all exact checks passed; interval sieve and asymptotics remain written steps")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit",type=int,default=500)
    run(parser.parse_args().limit)
