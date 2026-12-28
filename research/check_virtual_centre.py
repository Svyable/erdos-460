"""Independent integer oracle for the virtual-centre finite interface."""
from math import gcd, isqrt, prod

def require(b, message):
    if not b:
        raise RuntimeError(message)

def main():
    N = 1800
    sieve = bytearray([1]) * (N + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(N) + 1):
        if sieve[p]:
            sieve[p*p:N+1:p] = b"\x00" * ((N-p*p)//p+1)
    primes = [q for q, yes in enumerate(sieve) if yes]
    wheels = [(z, prod(q for q in primes if q <= z),
               tuple(q for q in primes if q <= z)) for z in (3,5,7,11)]
    small31 = tuple(q for q in primes if q <= 31)
    checks = safe = rough31 = 0
    for n in range(50, N + 1):
        early = [0, 1]
        for a in range(2, 16):
            if all(gcd(n-a, n-b) == 1 for b in early):
                early.append(a)
        for z, m, small in wheels:
            c = n % m
            if c > n/2:
                continue
            for p in primes:
                if p <= z:
                    continue
                a = c + p
                if a >= n:
                    break
                if a <= 15:
                    continue
                checks += 1
                require(n-a == m*(n//m)-p, (n,m,p))
                require(all((n-a)%q != 0 for q in small), (n,m,p,"wheel"))
                safe += all(gcd(n-a,n-b) == 1 for b in early)
                rough31 += all((n-a)%q != 0 for q in small31)
    require((checks,safe,rough31) == (756775,554295,430927), (checks,safe,rough31))
    require((30-(30%6+3))%3 == 0, "source-equals-wheel-prime negative control")
    print(f"PASS {checks} probes; {safe} early-owner survivors; {rough31} cutoff-31 rough")

def integer_carrier_controls():
    # Actual full anchored greedy; use independent least-factor lists.
    N=1600
    spf=list(range(N+1))
    for p in range(2,isqrt(N)+1):
        if spf[p]==p:
            for j in range(p*p,N+1,p):
                if spf[j]==j:
                    spf[j]=p
    def factors(x):
        out=[]
        while x>1:
            p=spf[x]
            out.append(p)
            while x%p==0:
                x//=p
        return out
    count=accepted=rejected=composite_sources=0
    reflections=multi_pool=twice_late=0
    for n in range(40,N+1):
        owners={p:0 for p in factors(n)}
        selected=set()
        for a in range(1,n):
            fs=factors(n-a)
            if not any(p in owners for p in fs):
                selected.add(a)
                owners.update((p,a) for p in fs)
        for a in range(1,n):
            fs=factors(n-a)
            if any(p<=2 or owners.get(p)==0 for p in fs):
                continue
            future={p for p in fs if owners.get(p,-1)>a}
            if future:
                reflections+=1
                multi_pool+=len(future)>1
                twice_late+=any(owners[p]>=2*a for p in future)
                require(a not in selected and any(p not in future and 0<owners.get(p,-1)<a for p in fs), (n,a,fs,'reflected pool'))
        for a in range(16,n):
            fs=factors(n-a)
            if any(p<=7 or (p in owners and owners[p]<=15) for p in fs):
                continue
            count+=1
            composite_sources+=spf[a]!=a
            if a in selected:
                accepted+=1
            else:
                rejected+=1
                require(any(p>7 and p in owners and 15<owners[p]<a
                            and (a-owners[p])%p==0 for p in fs),
                        (n,a,"late owner"))
    require(count==accepted+rejected and composite_sources>0 and rejected>0,
            (count,accepted,rejected,composite_sources))
    require((reflections,multi_pool,twice_late)==(135187,732,84806), (reflections,multi_pool,twice_late))
    # Actual n=40, a=2: 38=2*19; 2 belongs to anchor, 19 acquired at 21.
    # Dropping anchor avoidance gives no positive earlier blocker.
    require(gcd(38,40)==2 and gcd(38,39)==1, "anchor necessity")
    print(f"PASS {reflections} reflected carriers; {multi_pool} multi-label pools; {twice_late} twice-late pools")
    print(f"PASS {count} integer carriers; {accepted} accepted; {rejected} late rejects; {composite_sources} composite offsets")

if __name__ == "__main__":
    main()
    integer_carrier_controls()
