from collections import defaultdict
from fractions import Fraction
from itertools import product
from random import Random


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def factors(n):
    out = set()
    p = 2
    while p*p <= n:
        if n % p == 0:
            out.add(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.add(n)
    return out


def owners(n):
    seen = {}
    for d in range(n):
        fs = factors(n-d)
        if not fs.intersection(seen):
            seen.update((q,d) for q in fs)
    return seen


def check_endpoint(n):
    tau = owners(n)
    incidences = 0
    checks = 0
    shared = 0
    global_labels = defaultdict(Fraction)
    for P in (2,4,8,16,32):
        J = 3
        H = 2*J*P
        if H >= n:
            continue
        ps = [p for p in range(P+1,2*P+1) if factors(p)=={p}]
        by_label = defaultdict(list)
        by_offset = defaultdict(set)
        for p in ps:
            if tau.get(p,n) <= H:
                continue
            for j in range(J):
                d = n%p+j*p
                if not 0 < d < n:
                    continue
                fs = factors(n-d)
                for q in fs:
                    b = tau.get(q,n)
                    if 0 < b < d:
                        require((d-b)%q==0,"actual positive progression")
                        by_label[q].append((d,p,b))
                        by_offset[d].add(p)
                        incidences += 1
        K = max(map(len,by_offset.values()),default=0)
        for q, rows in by_label.items():
            b = tau[q]
            ds = {d for d,_,_ in rows}
            require(len(ds) <= (H-b)//q,"translated hit bound")
            mass = sum((Fraction(1,p) for _,p,_ in rows),Fraction())
            require(mass <= Fraction((H-b)//q*K,P),"weighted row bound")
            require(len({(d,p) for d,p,_ in rows})==len(rows),"no repeated incidence")
            global_labels[q] += mass
            checks += 1
        for q in by_label:
            if sum(tau[r]==tau[q] for r in by_label)>1:
                shared += 1
    for F in (1,2,5):
        groups = defaultdict(list)
        for q,w in global_labels.items():
            b = tau[q]
            if q >= F*b:
                groups[b].append((q,w))
        cap = max((q*w for q,w in global_labels.items()),default=Fraction())
        for b,rows in groups.items():
            require(F*b*sum((w for q,w in rows),Fraction()) <= len(rows)*cap,"far cap")
            checks += 1
    return incidences, checks, shared


def maxflow_units(rows, capacities):
    units = [tuple(ns) for w,ns in rows for _ in range(w)]
    best = 0
    def visit(i, caps, served):
        nonlocal best
        if i == len(units):
            best=max(best,served)
            return
        if served+len(units)-i <= best:
            return
        visit(i+1,caps,served)
        for b in units[i]:
            if caps[b]:
                caps[b]-=1
                visit(i+1,caps,served+1)
                caps[b]+=1
    visit(0,list(capacities),0)
    return best


def cut_check(rows, capacities):
    m=len(capacities)
    defect={}
    for bits in product((False,True),repeat=m):
        B={i for i,b in enumerate(bits) if b}
        demand=sum(w for w,ns in rows if set(ns)<=B)
        cap=sum(capacities[i] for i in B)
        defect[frozenset(B)]=(demand,cap)
    opt=max(0,max(d-c for d,c in defect.values()))
    require(sum(w for w,_ in rows)-maxflow_units(rows,capacities)==opt,"fractional cut equality")
    for B,(d,c) in defect.items():
        if d>c and all(dd<=cc for C,(dd,cc) in defect.items() if C<B):
            for b in B:
                dd,cc=defect[B-{b}]
                require(d-dd>=capacities[b]+d-c,"minimal-cut marginal")


def main():
    totals=[0,0,0]
    for n in range(3,601):
        for i,x in enumerate(check_endpoint(n)):
            totals[i]+=x
    require(totals==[8190,4938,1130],"exact regression counts")
    cut_check([(4,[0]),(4,[0])],[6])
    cut_check([(4,[0]),(4,[1])],[6,6])
    rng=Random(460)
    for _ in range(200):
        m=rng.randint(1,3)
        rows=[(rng.randint(1,3),[i for i in range(m) if mask>>i&1])
              for mask in [rng.randint(1,(1<<m)-1) for _ in range(3)]]
        cut_check(rows,[rng.randint(0,4) for _ in range(m)])
    print("PASS", totals, "actual incidence / cap / shared-label controls; 202 exact cut controls")


if __name__ == '__main__':
    main()
