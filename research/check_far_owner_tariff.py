from collections import defaultdict
from fractions import Fraction as F
from math import gcd, lcm

LIMIT=1600
facts=[[] for _ in range(LIMIT+1)]
for q in range(2,LIMIT+1):
    if not facts[q]:
        for m in range(q,LIMIT+1,q): facts[m].append(q)

def ledger(n):
    tau={}; sel=[]
    for b in range(n):
        fs=facts[n-b]
        if all(q not in tau for q in fs):
            sel.append(b)
            for q in fs: tau[q]=b
    independent=[]
    for b in range(n):
        if all(gcd(n-b,n-a)==1 for a in independent): independent.append(b)
    if sel!=independent: raise AssertionError(('ledger',n))
    return tau,sel

counts=defaultdict(int); first=None
for n in list(range(3,501))+[509, 720, 997, 1009, 1260, 1501, 1597, 1600]:
    tau,sel=ledger(n);counts['endpoints']+=1
    for q,b in tau.items():
        if b==0:continue
        for H in {b,min(n-1,b+q-1),min(n-1,b+q),n-1}:
            hits=[d for d in range(b+1,H+1) if q in facts[n-d]]
            if len(hits)!=(H-b)//q:raise AssertionError(('gap',n,b,q,H))
            quotients=[(n-d)//q for d in hits]
            M=(n-b)//q; length=(H-b)//q
            if len(quotients)!=len(set(quotients)) or any(
                not (0<m and M-length<=m<M) for m in quotients
            ):raise AssertionError(('quotient interval',n,b,q,H))
            counts['progressions']+=1
    pools=defaultdict(list)
    for q,b in tau.items():
        if b:pools[b].append(q)
    for b,qs in pools.items():
        product=1
        for q in qs:product*=q
        bits=sum(q.bit_length()-1 for q in qs)
        if (n-b)%product or bits>(n-b).bit_length()-1:
            raise AssertionError(('owner binary budget',n,b,qs))
        counts['binary_owner_fibers']+=1
    mass=defaultdict(F)
    for d in range(1,n):
        for p in facts[n-d]:
            if tau[p]<=d:continue
            for q in facts[n-d]:
                b=tau[q]
                if q==p or not 0<b<d:continue
                if (d-b)%q:raise AssertionError(('edge',n,d,p,q,b))
                mass[b,q]+=F(1,p);counts['incidences']+=1
                cofactor=(n-d)//p
                for Z in (1,2,3,5,11):
                    if p>Z and all(r>Z for r in facts[cofactor]):
                        quotient=(n-d)//q
                        if cofactor%q or not all(r>Z for r in facts[quotient]):
                            raise AssertionError(('rough quotient',n,d,p,q,Z))
                        counts['rough_quotient_transports']+=1
    W=sum((F(1,b) for b in sel if b),F(0))
    for T in (1,2,4,8):
        far={(b,q):m for (b,q),m in mass.items() if T*b<=q}
        fiber=defaultdict(int)
        for b,q in far:fiber[b]+=1
        K=max(fiber.values(),default=0);L=max((q*m for (b,q),m in far.items()),default=F(0))
        tot=sum(far.values(),F(0))
        if T*tot>K*L*W:raise AssertionError(('tariff',n,T))
        S=lcm(*(v.denominator for v in [W,L,*far.values(),*(F(1,b) for b in sel if b)]))
        Li=(L.numerator+L.denominator-1)//L.denominator
        if any(q*(S*m)>Li*S for (b,q),m in far.items()):raise AssertionError('scaled label')
        if T*(S*tot)>K*Li*(S*W):raise AssertionError('scaled tariff')
        if K>1:
            counts['shared_fiber_controls']+=1
            if first is None:first=(n,T,K)
        counts['tariff_checks']+=1
        resource={(b,q):m for (b,q),m in mass.items()
                  if T*b<=q*(q.bit_length()-1)}
        Lr=max((q*m for (b,q),m in resource.items()),default=F(0))
        totalr=sum(resource.values(),F(0));B=n.bit_length()-1
        if T*totalr>Lr*B*W:raise AssertionError(('resource tariff',n,T))
        Sr=lcm(*(v.denominator for v in
                 [W,Lr,*resource.values(),*(F(1,b) for b in sel if b)]))
        Lri=(Lr.numerator+Lr.denominator-1)//Lr.denominator
        if any(q*(Sr*m)>Lri*Sr for (b,q),m in resource.items()):
            raise AssertionError('resource scaled label')
        if T*(Sr*totalr)>Lri*B*(Sr*W):
            raise AssertionError('resource scaled tariff')
        counts['resource_tariff_checks']+=1
tau,_=ledger(7)
if not (tau[2]==tau[3]==1 and 2*(F(1,2)+F(1,3))>1):raise AssertionError('one-label shortcut')
tau,_=ledger(120)
if not (tau[7]==tau[17]==1 and (7).bit_length()-1+(17).bit_length()-1
        ==(119).bit_length()-1):raise AssertionError('mixed binary sizes')
if not (2*((2).bit_length()-1)>(2).bit_length()-1):
    raise AssertionError('duplicate binary label')
print(dict(counts),'first shared actual incidence fiber:',first)
