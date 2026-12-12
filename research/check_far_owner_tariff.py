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
            counts['progressions']+=1
    mass=defaultdict(F)
    for d in range(1,n):
        for p in facts[n-d]:
            if tau[p]<=d:continue
            for q in facts[n-d]:
                b=tau[q]
                if q==p or not 0<b<d:continue
                if (d-b)%q:raise AssertionError(('edge',n,d,p,q,b))
                mass[b,q]+=F(1,p);counts['incidences']+=1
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
tau,_=ledger(7)
if not (tau[2]==tau[3]==1 and 2*(F(1,2)+F(1,3))>1):raise AssertionError('one-label shortcut')
print(dict(counts),'first shared actual incidence fiber:',first)
