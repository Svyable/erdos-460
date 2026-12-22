"""Independent gcd scan and trial division. Run from research/depth460."""
from math import gcd, isqrt

def factors(x):
    out = []
    for d in range(2, isqrt(x)+1):
        while x % d == 0:
            x //= d
            out.append(d)
    if x > 1:
        out.append(x)
    return out

def check(ok):
    if not ok:
        raise ValueError((n, H, a))

F = [[], []] + [factors(i) for i in range(2, 2501)]
count = leaks = profiles = 0
for n in range(8, 2501, 6):
    selected = [0]
    for a in range(1, n):
        if all(gcd(n-a, n-b) == 1 for b in selected):
            selected.append(a)
    S = set(selected)
    for H in range(4, n):
        if F[H] == [H] and (n-2) % H:
            break
        profiles += 1
        seen = []
        for a in range(4, n):
            count += 1
            L, M = F[a-2], F[n-a]
            if len(L) == 1 and a > 4 and a <= 2*H+2:
                check((a not in S) == (F[a] == [a] and n % a == 0))
            if a not in S:
                continue
            if len(L) > 1 and L[0] <= H:
                seen.append(a)
                q = L[0]
                check(q+2 > H and F[q+2] == [q+2] and n % (q+2) == 0)
            elif len(L) > 1:
                check(a-2 >= (H+1)**len(L))
            if not M or M[0] > a:
                x = (H+1)**len(L)
                check(x+2+(x+3)**len(M) <= n)
        check(len(seen) <= 1)
        leaks += len(seen)
print(profiles, 'profiles,', count, 'offset checks,', leaks, 'exceptions')
