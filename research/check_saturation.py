from math import prod, isqrt

N = 4096
lp = list(range(N + 1))
for p in range(2, isqrt(N) + 1):
    if lp[p] == p:
        for j in range(p*p, N+1, p):
            lp[j] = min(lp[j], p)
lp[1] = N+1
tests = frozen = 0
for n in range(5, N+1):
    quiet = True
    for a in range(3, min(n, 65)):
        quiet &= lp[n-a] <= a
        if a % 2:
            continue
        modulus = prod(p for p in range(2, a+1) if lp[p] == p)
        assert quiet == ((n-n%2) % modulus == 0), (n, a)
        tests += 1
        frozen += quiet
print("prefix checks and exact saturations", tests, frozen)
