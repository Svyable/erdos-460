#!/usr/bin/env python3
"""One-target gap product, on independently reconstructed actual histories."""
from math import prod
from check_owner_window import actual_scan, factors, require


def inspect(n,b,p,J,labels,slots,owner):
    require(b < owner.get(p,n), ('target not late',n,b,p))
    require(len(labels)==len(set(labels)), ('repeated labels',labels))
    gaps=[abs(n%p+j*p-b) for j in range(J)]
    M=max(b,J*p)
    require(all(0<g<M for g in gaps), ('gap bounds',n,b,p,J,gaps,M))
    for q in labels:
        j=slots[q]
        require(owner[q]==b, ('wrong owner',q,b))
        require(0<=j<J and j<n//p, ('cofactor boundary',j))
        require((n//p-j)%q==0 and gaps[j]%q==0, ('divisibility',q,j))
    Q=prod(labels)
    require(prod(gaps)%Q==0 and Q<M**J, ('product',n,b,p,J,Q))


def controls():
    _,o=actual_scan(73)
    require(o[5]==8 and o[7]==24, 'n73 actual owners')
    inspect(73,8,7,1,[5],{5:0},o)
    require(73%7<8 and abs(73%7-8)==5, 'absolute gap necessary')
    _,o=actual_scan(466)
    inspect(466,1,7,5,[3,5,31],{3:0,5:1,31:4},o)
    require(31**6>35**5, 'repeated label count is invalid')
    require(abs(43%2-1)==0 and actual_scan(43)[1][2]==1, 'late boundary')
    _,o=actual_scan(8)
    inspect(8,0,3,1,[2],{2:0},o)
    require(prod([])==1, 'J0 strict-power boundary')


def main():
    controls()
    primes=[p for p in range(2,101) if factors(p)==(p,)]
    windows=multilabel=earlier=0
    for n in range(2,501):
        selected,owner=actual_scan(n)
        for b in selected:
            if b==0 or n-b==1:
                continue
            for p in primes:
                if p>=n or owner.get(p,n)<=b:
                    continue
                for J in (1,2,3,5,7):
                    slots={}
                    for q in factors(n-b):
                        for j in range(min(J,n//p)):
                            if (n//p-j)%q==0:
                                slots[q]=j
                                break
                    if not slots:
                        continue
                    inspect(n,b,p,J,list(slots),slots,owner)
                    windows+=1
                    multilabel+=len(slots)>1
                    earlier+=any(n%p+j*p<b for j in slots.values())
    require(windows>0 and multilabel>0 and earlier>0, 'coverage absent')
    print('PASS', {'endpoints':499,'windows':windows,
                   'multi_label':multilabel,'earlier_slots':earlier})

if __name__=='__main__':
    main()
