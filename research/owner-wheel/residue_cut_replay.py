"""Independent gcd/factor replay of the first-odd residue and joint budget."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod

def need(pred, *ctx):
    if not pred:
        raise AssertionError(ctx)

@lru_cache(maxsize=50000)
def factors(m):
    need(m > 0, m)
    out = []
    d = 2
    while d*d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        out.append(m)
    return tuple(out)

def primes(m):
    return [p for p in range(2, m+1) if factors(p) == (p,)]

def scan(n, stop, direct):
    active = [0]
    used = set(factors(n))
    selected = set()
    for a in range(1, min(n,stop+1)):
        fp = factors(n-a)
        choose = used.isdisjoint(fp)
        if direct:
            need(choose == all(gcd(n-a,n-b)==1 for b in active), n,a)
        if choose:
            selected.add(a)
            active.append(a)
            used.update(fp)
    return selected

def quarter(n,a):
    return 0 < a < n and all(a < 4*p for p in factors(n-a))

def weight(A):
    return sum((Fraction(1,a) for a in A),Fraction(0))

def window(n,L,U,F,S):
    Y = max(factors(n),default=1)
    need(n % 6 == 0 and 12 <= L <= U < n, n,L,U)
    A = {a for a in range(L,U+1) if a > 3*Y and quarter(n,a)}
    P = {}
    for p in primes(U//2):
        if p == 2:
            continue
        # Independent direct enumeration, not the Lean formula.
        matches = [b for b in range(1,2*p,2) if (n-b)%p==0]
        need(len(matches)==1,n,p,matches)
        b = matches[0]
        r = n % p
        need(b == (r if r%2 else r+p),n,p,b)
        a = b+2*p
        if L<=a<=U and a<n and 2*b<a and gcd(n-b,n)==1 and quarter(n,a):
            P[p]=(b,a)
    image = {a for b,a in P.values()}
    live = {p:(b,a) for p,(b,a) in P.items() if b in S}
    live_image = {a for b,a in live.values()}
    omitted = A-S
    cut = A-image
    need(omitted==A&live_image and cut<=S,n,L,U,A,omitted,live)
    Q=L//4+1
    K=0
    power=1
    while power<n:
        power*=Q
        K+=1
    fibres=defaultdict(list)
    for p,(b,a) in live.items():
        fibres[b].append((p,a))
    budget=Fraction(0)
    live_weight=Fraction(0)
    for b,rows in fibres.items():
        ps=sorted(p for p,a in rows)
        aa=sorted(a for p,a in rows)
        need(0<b<n and b%3 and b in S,n,b)
        need(all(Q<=p for p in ps),n,b,ps)
        need((n-b)%prod(ps)==0,n,b,ps)
        need(Q**len(ps)<=n-b<n<=Q**K,n,b,ps)
        need(all(a+12<=c for a,c in zip(aa,aa[1:])),n,b,aa)
        cap=min((U-L)//12+1,K-1)
        need(len(ps)<=cap,n,b,rows,cap)
        w=weight(aa)
        tariff=Fraction(cap,max(L,2*b))
        need(w<=tariff,n,b,w,tariff)
        budget+=tariff
        live_weight+=w
    need(weight(omitted)<=live_weight<=budget,n,L,U)
    D={d for d in range(U+1,isqrt(n-1)+1)
       if all(F*d<p for p in factors(n-d))}
    need(D<=S,n,U,F,D-S)
    need(weight(cut)+weight(D)<=weight(S),n,L,U,F)
    need(weight(A)+weight(D)<=weight(S)+budget,n,L,U,F)
    # Strictly stronger filter than the raw prime-band count.
    raw=sum(1 for p in primes(U//2) if L<4*p)
    need(len(image)<=len(P)<=raw,n,L,U,raw,P)
    return (len(A),len(omitted),len(cut),int(len(image)<raw),
            max(map(len,fibres.values()),default=0),weight(cut)+weight(D))

def main():
    total=[0,0,0,0,0]
    windows=0
    for n in range(6,2401,6):
        Y=max(factors(n))
        L=max(12,3*Y+1)
        D=isqrt(n-1)
        if L>D:
            continue
        S=scan(n,D,True)
        for U in sorted({L,min(D,2*L),D}):
            for F in (1,2,4):
                row=window(n,L,U,F,S)
                for j in range(4):
                    total[j]+=row[j]
                total[4]=max(total[4],row[4])
                windows+=1
    print("small gcd windows:",windows,"A,rejected,cut,strict improvement,max fibre:",*total)
    ps=(2,3,5,7,11,13,17,19,23)
    for j in range(4,len(ps)+1):
        n=prod(ps[:j])
        D=isqrt(n-1)
        L=max(12,3*ps[j-1]+1)
        if L>D:
            continue
        S=scan(n,D,ps[j-1]<=19)
        vals=[]
        for U in sorted({min(D,2*L),min(D,3*L),D//2 if D//2>=L else L}):
            for F in (1,2,4):
                row=window(n,L,U,F,S)
                vals.append(row[-1])
                if ps[j-1]==19 and U>=149:
                    need(31 in S and 89 not in S and 149 not in S and
                         quarter(n,89) and quarter(n,149) and
                         (n-31)%(29*59)==0, n)
        print("primorial",ps[j-1],"windows",len(vals),
              "minimum sampled joint-cut weight (floor in millionths)",min(vals)*10**6//1)
    n=prod(ps[:8])
    S=scan(n,149,True)
    need(31 in S and 89 not in S and 149 not in S,n)
    need(quarter(n,89) and quarter(n,149),n)
    need(not quarter(18,12) and 3 in factors(18-12), "a=4p equality fails")
    need(not quarter(18,18), "strict a<n")
    need(total[1]>0 and total[2]>0 and total[3]>0, "positive/falsifier coverage")
    print("positive, reuse falsifier and strict boundary checks passed")

if __name__=="__main__":
    main()
