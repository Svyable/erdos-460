from math import isqrt
N = 4096
lp = list(range(N+1))
for p in range(2, isqrt(N)+1):
    if lp[p] == p:
        for j in range(p*p, N+1, p):
            lp[j] = min(lp[j], p)
lp[1] = N+1
improved = recovered = 0
bands = loose = tight = loss = 0
for n in range(N+1):
    for i in range(max(0, n.bit_length()-1)):
        L = 2**(i+1)
        dead = [n-a for a in range(L+1, min(n,2*L+1)) if L < lp[n-a] <= a]
        pairs = [(p,n//p-1) for p in range(L+1,min(n//2,2*L)+1)
                 if lp[p]==p and p+n%p<=2*L]
        owners = [(p,q) for p,q in pairs if lp[q]>=p]
        assert sorted(p*q for p,q in owners)==sorted(dead)
        low = sum(lp[q]>2*L for p,q in pairs)
        high = sum(lp[q]>L for p,q in pairs)
        assert low <= len(dead) <= high
        cand = [n-a for a in range(L+1, min(n,2*L+1)) if L < lp[n-a]]
        witnesses = [p*q for p,q in pairs if lp[q] > L]
        margin = [0]*4
        for m in cand:
            margin[m%4] += 1
        for m in witnesses:
            margin[m%4] -= 1
        S = {m for m in cand if margin[m%4]>0}
        deficit = len(S) - sum(m in S for m in witnesses)
        global_deficit = max(len(cand)-high,0)
        assert global_deficit <= deficit <= len(cand)-len(dead)
        improved += deficit > global_deficit
        recovered += deficit-global_deficit
        bands += 1
        loose += high
        tight += low
        loss += len(dead)
print(bands, tight, loss, loose)
print("mod 4 improved bands and recovered units:", improved, recovered)
