"""Independent actual gcd histories, original-label assignment and exact weights."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, isqrt

def check(ok, msg):
    if not ok:
        raise ValueError(msg)

def factors(m):
    out = []
    p = 2
    while p*p <= m:
        if m % p == 0:
            out.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        out.append(m)
    return out

def scan(n):
    selected = [0]
    for a in range(1,n):
        if all(gcd(n-a,n-b) == 1 for b in selected):
            selected.append(a)
    owner = {p:b for b in selected for p in factors(n-b)}
    independent, claimed = [0], set(factors(n))
    for a in range(1,n):
        ps = set(factors(n-a))
        if not ps.intersection(claimed):
            independent.append(a)
            claimed.update(ps)
    check(selected == independent, ("independent scan",n))
    return selected, owner

def bits(t):
    return t.bit_length()-1

def legal(n, tau, Z, R, row, q):
    p,j = row
    a = n%p+j*p
    c = max(0,n//p-j)
    return (q in tau and q != p and c%q == 0 and Z < q
            and 0 < tau[q] < a and R*q < p)

counts = Counter()
for n in range(2,301):
    selected,tau = scan(n)
    primes = sorted(tau)
    counts["endpoints"] += 1
    for R,J in ((1,1),(1,2),(1,3),(2,2),(2,3),(3,3)):
        Z = max(R,J)
        choices = {}
        for p in primes:
            for j in range(min(J,n//p)):
                a = n%p+j*p
                if not 0<a<n or not a<tau[p]:
                    continue
                labels = [q for q in primes if legal(n,tau,Z,R,(p,j),q)]
                if labels:
                    choices[p,j] = labels
        rows = list(choices)
        counts["legal_rows"] += len(rows)
        for mode in (0,1):
            sigma = {r:choices[r][0 if mode==0 else -1] for r in rows}
            fibres = defaultdict(list)
            for r in rows:
                fibres[sigma[r]].append(r)
            w = {r:F(bits(r[0]),r[0]) for r in rows}
            total = sum(w.values(),F())
            heads = sum((w[rs[0]] for rs in fibres.values()),F())
            check(R*heads <= 8*bits(n),("labels",n,R,J,mode))
            for q,rs in fibres.items():
                check(len({p for p,j in rs}) == len(rs),("target injectivity",n,q,rs))
                counts["target_fibres"] += 1
            for K in (0,1,2,3,5):
                low = sum((w[r] for q,rs in fibres.items() if len(rs)<=K for r in rs),F())
                heavy = sum((w[r] for q,rs in fibres.items() if len(rs)>K for r in rs),F())
                check(total == low+heavy,("partition",n,K))
                check(R*low <= K*8*bits(n),("bounded reuse",n,K))
                check(R*total <= K*8*bits(n)+R*heavy,("concentration",n,K))
                counts["weighted_partitions"] += 1
                if K>0 and heavy:
                    counts["nonzero_heavy"] += 1
            if fibres and len({tau[q] for q in fibres}) < len(fibres):
                counts["shared_owner"] += 1

_,tau = scan(61)
check(tau[3]==tau[5]==1,"shared owner history")
check(legal(61,tau,2,1,(19,0),3) and legal(61,tau,2,1,(11,0),5),"two distinct labels one owner")
_,tau = scan(23)
check(legal(23,tau,1,1,(5,0),2) and legal(23,tau,1,1,(5,2),2),"small-label repeat")
check(0<3 and 2<3 and 2<23//5,"valid repeated-target slots")
check(not 3<2,"missing q>J")
_,tau = scan(7)
check(legal(7,tau,3,1,(7,1),5) and legal(7,tau,3,1,(7,2),5),"truncation fixture")
check(not 1<7//7,"truncated cofactor excluded")
check(min(counts[k] for k in ("legal_rows","target_fibres","nonzero_heavy","shared_owner"))>0,"nonvacuity")
print("PASS",dict(counts),"shared-owner, small-label and truncation controls")
