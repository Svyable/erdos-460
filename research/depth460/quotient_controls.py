from math import gcd
N=1600
spf=list(range(N+1))
for p in range(2,N+1):
    if spf[p]==p:
        for m in range(p*p,N+1,p):
            if spf[m]==m: spf[m]=p
def factors(a):
    ret=set()
    while a>1:
        p=spf[a]
        ret.add(p)
        a//=p
    return ret
fs=[factors(a) for a in range(N+1)]
primes=[p for p in range(2,N+1) if spf[p]==p]
cases=rejects=0
longest=(0,None)
ghost=None
for n in range(3,N+1):
    owner={p:0 for p in fs[n]}
    picked={0}
    for a in range(1,n):
        if a==1 or not (fs[n-a]&owner.keys()):
            picked.add(a)
            for q in fs[n-a]:
                if q in owner: raise RuntimeError("not coprime")
                owner[q]=a
    for p in primes:
        if p>=n:break
        m,r=divmod(n,p)
        if r<=1: continue
        stop=(owner[p]-r)//p
        if stop<0 or r+p*stop!=owner[p]:raise ValueError("owner")
        for k in range(stop+1):
            a=r+p*k
            timed=[q for q in fs[m-k] if q!=p and owner[q]<a]
            if bool(timed)!=(a not in picked):raise ValueError("timed quotient mismatch")
            if any(q not in fs[n-a] for q in timed):raise ValueError("factor lift")
            cases+=1
            rejects+=bool(timed)
        if stop>longest[0]:longest=(stop,(n,p,r,m,owner[p]))
        if ghost is None and stop+1<m:
            T=r+p*(stop+1)
            if all(any(q!=p and owner[q]<T for q in fs[m-k]) for k in range(stop+2)):
                ghost=(n,p,r,m,stop+1,owner[p],[(k,sorted(q for q in fs[m-k] if q!=p and owner[q]<T)) for k in range(stop+2)])
print("exact prefix cases",cases,"rejects",rejects,"longest",longest,"untimed false converse",ghost)
