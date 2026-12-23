from fractions import Fraction
from math import gcd, isqrt

def prime(d):
    return d > 1 and all(d%p for p in range(2,isqrt(d)+1))

def scan(Q,Y,e):
    chosen = [Q+e]
    for d in range(1-e, min(max(12*Y+30,106),Q)):
        if all(gcd(Q-d,m)==1 for m in chosen):
            chosen.append(Q-d)
    return {Q-m for m in chosen[1:]}

P=1
checks=0
first=None
counts=[0,0,0]
for Y in range(2,100):
    if prime(Y):
        P *= Y
    for k in range(1,59 if Y==2 else 21):
        Q=k*P
        a,b=scan(Q,Y,0),scan(Q,Y,1)
        for d in range(1,min(Q,3*Y+1)):
            expected=gcd(Q-d,Q)==1 and (d==1 or gcd(Q-d,Q-1)==1)
            assert (d in a)==expected
            assert (d in b)==(expected and gcd(Q-d,Q+1)==1)
            if k==1 and d<=2*Y:
                assert (d in a and d in b)==(d==1 or prime(d) and Y<d)
            checks+=1
        direct={d for d in a if gcd(Q-d,Q+1)>1}
        new=b-a-{0}
        indirect=a-b-direct
        assert direct.isdisjoint(b)
        if Q==116:
            assert 5 in direct and 39 in new and 105 in indirect
        for i,ds in enumerate((direct,new,indirect)):
            counts[i]+=len(ds)
            if ds:
                assert direct
                assert min(direct)+1 >= 2*(Y+1)
                assert min(ds) >= min(direct)+2*i*(Y+1)
        if k==1:
            t=((Y+1).bit_length()-1)//2
            assert t*len(direct)<=Y
            if t:
                assert sum(Fraction(1,d) for d in direct)<=Fraction(1,2*t)
        if first is None and (b-a-{0}):
            first=(Y,Q,min(b-a-{0}))
print("paired checks, first new offset beyond cutoff",checks,first)
assert all(counts)
print("direct, released, indirect",counts)

# Independent full scans using prime support, without depth truncation.
N = 7903
factors = [set() for _ in range(N+1)]
for p in range(2,N+1):
    if not factors[p]:
        for m in range(p,N+1,p):
            factors[m].add(p)

def full(n):
    selected, used = set(), factors[n].copy()
    for m in range(n-1,0,-1):
        if used.isdisjoint(factors[m]):
            used.update(factors[m])
            selected.add(m)
    return selected

def mass(q,s):
    return sum((Fraction(1,q-m) for m in s),Fraction())

def check_charge(q,n,a,children,parents):
    step = 2 if q%2==0 else 1
    cap, assigned = {}, {}
    for b in parents:
        available = factors[b]-factors[n]
        for c in a:
            if b<c:
                available.difference_update(factors[c])
        assert len(available)<len(factors[b])
        cap[b]=sum((Fraction(1,q-b+step*p) for p in available),Fraction())
        if len(factors[b])<=2:
            assert cap[b]<=Fraction(1,q-b)
        assigned[b]=set()
    for m in children:
        b=max(b for b in parents if b>m and gcd(m,b)>1)
        assigned[b].add(m)
    assert all(mass(q,assigned[b])<=cap[b] for b in parents)
    assert mass(q,children)<=sum(cap.values())
    return sum(max(0,c-Fraction(1,q-b)) for b,c in cap.items()),assigned

def peel(q,k,parents,losses,reverse=False):
    r=set(losses)
    passes=0
    while True:
        before=len(r)
        for z in sorted(parents,reverse=reverse):
            family={m for m in r if m<z and gcd(m,z)>1}
            if family and mass(q,family)<=Fraction(k,q-z):
                r-=family
        if len(r)==before:
            break
        passes+=1
    assert mass(q,losses)<=k*mass(q,parents)+mass(q,r)
    for z in parents:
        family={m for m in r if m<z and gcd(m,z)>1}
        if family:
            assert mass(q,family)>Fraction(k,q-z)
            assert len(family)>k
    return r,passes

# Equality must peel. In the second example 14 becomes affordable
# only after 15 removes their shared child 6.
assert peel(16,1,{12},{4,10})==(set(),1)
assert peel(22,1,{14,15},{6,7})==(set(),2)
assert peel(22,1,{14,15},{6,7},True)==(set(),1)
checks_peel=0
# Use exact fractions. The independent scan includes all primes
# through the endpoint, even when they never label a change.
def budget(q,a,b,losses,fresh):
    h=[Fraction(1)]
    for r in range(q+1):
        delta=Fraction(1,r) if factors[r]=={r} and q%r else 0
        h.append(h[-1]+delta)
    if q<=600:
        fee=[1/h[r]-1/h[r+1] for r in range(q+1)]
        bills={m:sum((fee[p] for p in factors[m]),Fraction()) for m in a}
        assert sum(bills.values())<=1-1/h[q]
        dropped={m for m in a if bills[m]>=Fraction(1,q-m)}
        assert mass(q,dropped)<=1-1/h[q]
        for m in a-dropped:
            assert all(q-m<p*h[p]*h[p+1] for p in factors[m])
    if q%2:
        return
    labels=set()
    changes=losses|fresh
    for m in changes:
        other=b|{q+1} if m in losses else a
        z=max(z for z in other if z>m and gcd(z,m)>1)
        p=min(factors[m]&factors[z])
        assert p not in labels and q%p and 2*p<=q+1-m
        labels.add(p)
    if q<=600:
        assert sum(2/((q+1-m)*h[q+1-m]**2) for m in changes)<=1-1/h[q+1]
    for x in {0,q//2}|{(q+1-m)//2 for m in changes}:
        assert 2*mass(q+1,{m for m in changes if q+1-m<=2*x+1})<=h[x+1]-1

centers = list(range(1,601))+[2310,7902]
for q in centers:
    a,b=full(q),full(q+1)
    fresh=b-a-{q}
    roots={m for m in a if gcd(m,q+1)>1}
    losses=a-b
    budget(q,a,b,losses,fresh)
    extra,assigned=check_charge(q,q,a,losses-roots,fresh)
    check_charge(q,q+1,b,fresh,losses)
    assert mass(q,a)+Fraction(1,q+1)<=mass(q+1,b)+mass(q,roots)+extra
    distant={m for m in losses if any((q-z)**2<=q-m and gcd(z,m)>1 for z in fresh)}
    shallow={m for m in a if any(p*p<=q-m for p in factors[m])}
    assert mass(q,shallow)<=1
    clean=losses-roots-distant-shallow
    for k in (1,2,4):
        r,_=peel(q,k,fresh,clean)
        assert r==peel(q,k,fresh,clean,True)[0]
        for m in r:
            assert (q-m)**(k+1)<=q**4
            assert all(p*p>q-m for p in factors[m])
            blockers={z for z in fresh if m<z and gcd(m,z)>1}
            assert blockers and all(q-m<(q-z)**2 for z in blockers)
            for z in blockers:
                assert k<sum(u<z and gcd(u,z)>1 for u in r)<len(factors[z])
        if q==7902 and k==1:
            assert {7781,7799}<=r
        if q in (6,30,210,2310):
            assert mass(q,shallow)<=Fraction(1,{6:3,30:5,210:7,2310:11}[q])
        checks_peel+=1
    if q==25:
        assert 7 in distant
    if q in (6,30,210,2310):
        assert mass(q,distant)<=1
    if q==7902:
        assert assigned[7843]=={7781,7799}
        assert mass(q,assigned[7843])>Fraction(1,59)
print("full scans in both directions",len(centers))
print("peeling checks",checks_peel)
