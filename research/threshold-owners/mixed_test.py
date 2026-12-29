"""Exhaust every mix of greedy and rough requests on small frozen bands."""
from math import gcd


def check(n, width):
    S = []
    for d in range(n):
        if all(gcd(n-d,n-a)==1 for a in S):
            S.append(d)
    owner = {p:next((a for a in S if (n-a)%p==0),n)
             for p in range(2,n) if all(p%q for q in range(2,p))}
    clean = {d for d in range(1,n) if all(gcd(n-d,n-a)==1 for a in range(d))}
    live = {d:width*((d-1)//width) for d in range(1,n)}
    live = {d:l for d,l in live.items() if all(gcd(n-d,n-a)==1 for a in S if a<=l)}
    possible = {}
    for d,l in live.items():
        for rough in [False,True]:
            if d in (clean if rough else S):
                continue
            witnesses = []
            for p,a in owner.items():
                if p>d or (n-d)%p or not l<a<=d:
                    continue
                if d in S:
                    assert rough and a==d and 0<n%p and n%p not in clean
                else:
                    assert a<d and a in live
                assert all(gcd(n-a,n-e)==1 for e,b in live.items() if b>l)
                witnesses.append(p)
            assert witnesses,(n,width,d,rough)
            possible[d,rough] = min(witnesses)
    for mask in range(1<<len(live)):
        tags = {}
        for i,(d,l) in enumerate(live.items()):
            p = possible.get((d,bool(mask>>i&1)))
            if p is not None:
                assert tags.setdefault(owner[p],l)==l
    return 1<<len(live)


if __name__ == '__main__':
    print("mixed systems",sum(check(n,w) for n in range(2,19) for w in (1,2,4,7,18)))
