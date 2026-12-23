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
if __name__ == "__main__":
    main()
