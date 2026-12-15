#!/usr/bin/env python3
"""Exact regressions for rough-owner transport; not an asymptotic proof."""
from collections import defaultdict
from fractions import Fraction
from math import gcd

def require(test, context):
    if not test:
        raise RuntimeError(context)

def factors(m):
    out, p = [], 2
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
    selected, owner = [], {}
    for d in range(n):
        if all(gcd(n-d,n-b)==1 for b in selected):
            selected.append(d)
            for q in factors(n-d):
                require(q not in owner, ("duplicate owner",n,q))
                owner[q]=d
    return selected,owner

def rough(m,z):
    return m>0 and all(q>z for q in factors(m))

def main():
    counts=dict(endpoints=0,incidences=0,rough_transfers=0,
                grouped_capacities=0,rational_capacities=0)
    for n in range(2,901):
        _,owner=scan(n)
        counts["endpoints"]+=1
        groups=defaultdict(list)
        for p in owner:
            for j in range(min(8,n//p)):
                d=n%p+j*p
                if not (0<d<n and d<owner[p]): continue
                c=n//p-j
                for q in factors(c):
                    b=owner[q]
                    if not 0<b<d: continue
                    counts["incidences"]+=1
                    require((d-b)%q==0,("gap",n,p,j,q))
                    m,t,ell=(n-b)//q,(d-b)//q,c//q
                    require(t>=1 and t<m and m==t+p*ell,("coordinates",n,p,j,q))
                    for z in (1,2,3,5,7):
                        if p>z and rough(c,z):
                            counts["rough_transfers"]+=1
                            require(rough(m-t,z),("roughness",n,p,j,q,z))
                            groups[q,z].append((p,j,d))
        for (q,z),rows in groups.items():
            b=owner[q]
            h=max(row[2] for row in rows)
            m=(n-b)//q
            indices={t for t in range(1,(h-b)//q+1) if t<m and rough(m-t,z)}
            by_offset=defaultdict(list)
            for p,j,d in rows: by_offset[d].append((p,j))
            k=max(map(len,by_offset.values()))
            require(len(rows)<=k*len(indices),("row cap",n,q,z))
            counts["grouped_capacities"]+=1
            for mass in (lambda p,j:Fraction(1,p),lambda p,j:Fraction(j+1,p)):
                weights=[sum((mass(p,j) for p,j in labels),Fraction())
                         for labels in by_offset.values()]
                require(sum(weights,Fraction())<=max(weights)*len(indices),
                        ("rational cap",n,q,z))
                counts["rational_capacities"]+=1
    _,own=scan(721)
    require(own[5]==1 and own[11]==50 and own[13]==32,"721 owners")
    for p in (11,13):
        d,c=721%p,721//p
        require(8<p<=16 and 2*5<p and own[p]>16 and rough(c,3),"721 good")
        require([s for s in factors(c) if 0<own[s]<d]==[5] and d==6,"721 blocker")
    indices=[t for t in range(1,4) if rough(144-t,3)]
    require(indices==[1] and 2>len(indices),"multiplicity K is necessary")
    _,own=scan(43)
    require(own[7]==1 and own[5]>8 and rough(7,5),"size control setup")
    require(not rough((43-1)//7-(8-1)//7,5),"p>Z is necessary")
    _,own=scan(23)
    require(own[2]==1 and own[5]>3,"cofactor setup")
    require(not rough(4,2) and not rough((23-1)//2-(3-1)//2,2),"cofactor needed")
    _,own=scan(173)
    require(own[5]==18 and own[29]==144,"suffix owners")
    require(173%29==28 and 173//29==5 and 4*5<29,"suffix row")
    require((32-18)//5==2<4 and 32//5==6>=4,"full envelope required")
    _,own=scan(43)
    require(own[7]==1 and own[5]==18 and 43%5+5==8,"ratio fixture")
    require(16//7==2<2*2 and not 2*7<5,"small label condition needed")
    require((6-6)//5==0,"strict chronology excludes self row")
    require(sum([],Fraction())==0,"empty family boundary")
    print("ROUGH_OWNER_REPLAY_PASS",counts)

if __name__=="__main__":
    main()

