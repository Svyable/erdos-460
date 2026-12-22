from math import gcd, prod
def require(test, data):
    if not test:
        raise RuntimeError(data)
def prime(p):
    return p>=2 and all(p%d for d in range(2,int(p**0.5)+1))
def scan(n,B,anchor):
    S = [0] if anchor else []
    for a in range(1,B+1):
        if a==1 or all(gcd(n-a,n-b)==1 for b in S):
            S.append(a)
    return S
try_count=defect_count=forced_count=0
P=[p for p in range(2,58) if prime(p)]
for n in range(3,1501):
    B=min(n-1,57)
    for anchored in (True,False):
        S=set(scan(n,B,anchored))
        for p in P:
            for r in range(min(p,B-p+1)):
                if r in S:
                    continue
                a=r+p
                if not a<n: continue
                try_count+=1
                defects=[q for q in P if q<=a and (n-r)%q!=0 and p%q==(n-r)%q]
                if a not in S:
                    defect_count+=1
                    require(bool(defects),(n,r,p,anchored,S))
                if not defects:
                    forced_count+=1
                    require(a in S,(n,r,p,anchored,S))
prefixes=rough=roots=0
for B in range(4,53):
    ps=[p for p in P if p<=B]
    for k in (1,2,7):
        n=k*prod(ps)+2
        S=set(scan(n,B,True))-{0}
        expected={1,3}|{p+2 for p in ps if p>2 and p+2<=B}
        require(S==expected,(n,B,k,S,expected))
        prefixes+=1
        for a in S:
            R=all((n-a)%p for p in ps if p<=a)
            require(R==(a in (1,3)),(n,a))
            rough+=1
        for p in ps:
            if p>2 and p+2<=B:
                require(n%p==2 and 2 not in S and p+2 in S,(n,p))
                roots+=1
require(scan(212,7,True)==[0,1,3,5,7] and scan(212,7,False)==[1,2,3],'convention')
print(f'{try_count} retry cases, {defect_count} rejected retries, {forced_count} defect-free recoveries')
print(f'{prefixes} exact CRT prefixes, {rough} rough checks, {roots} zero-root second visits')
