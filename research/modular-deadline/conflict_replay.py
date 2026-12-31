"""Exact conflict-cover certificates and a cover-only falsifier.

All verifications use Fraction and explicit exceptions. No LP optimizer,
floating-point tolerance, or asymptotic inference is used.
"""
from fractions import Fraction as F
from itertools import combinations
from math import gcd
from replay import deadlines, factors, need, scan


def relation(n,c,a):
    return c<=a and gcd(n-c,n-a)>1


def certificate(n):
    selected=scan(n)[0]
    B=set(selected)-{0,n-1}
    rows=[a for a in range(1,n-1) if gcd(n,a)==1]
    charges={a:F(1,a) for a in B}
    penalties={}
    # Repair rejected owner columns from later offsets to earlier offsets.
    for c in reversed(rows):
        if c in B:
            continue
        load=sum((v for a,v in charges.items() if relation(n,c,a)),F(0))
        delta=max(F(0),load-F(1,c))
        if delta:
            blockers=[b for b in B if b<c and gcd(n-b,n-c)>1]
            need(bool(blockers),'missing genuine earlier blocker',n,c)
            b=min(blockers)
            penalties[b,c]=delta
            charges[b]+=delta
    need(all(v>=0 for v in charges.values()),'charge signs',n)
    for (b,c),v in penalties.items():
        need(v>=0 and b<c and gcd(n-b,n-c)>1,'conflict edge',n,b,c)
    for c in rows:
        load=sum((v for a,v in charges.items() if relation(n,c,a)),F(0))
        payment=sum((v for edge,v in penalties.items() if c in edge),F(0))
        need(load<=F(1,c)+payment,'capacity',n,c)
    objective=sum(charges.values(),F(0))-sum(penalties.values(),F(0))
    actual=sum((F(1,a) for a in B),F(0))
    need(objective==actual,'exact objective',n,objective,actual)
    return B,charges,penalties


def cover_gap():
    n=353
    selected=scan(n)[0]
    B=set(selected)-{0,n-1}
    need({18,30}<=B,'removed rows genuinely selected')
    need(not ({13,286,334}&B),'added slots genuinely rejected')
    Y=(B-{18,30})|{13,286,334}
    rows=[a for a in range(1,n-1) if gcd(n,a)==1]
    need(len(rows)==351,'prime anchor')
    need(all(gcd(n,c)==1 for c in Y),'anchor-compatible slots')
    for a in rows:
        need(any(relation(n,c,a) for c in Y),'uncovered row',a)
    actual=sum((F(1,a) for a in B),F(0))
    cover=sum((F(1,c) for c in Y),F(0))
    gap=F(1,18)+F(1,30)-F(1,13)-F(1,286)-F(1,334)
    need(gap==F(5884,1074645)>0 and actual-cover==gap,'exact cover saving')
    conflicts=[(b,c,gcd(n-b,n-c)) for b,c in combinations(sorted(Y),2)
               if gcd(n-b,n-c)>1]
    need(conflicts==[(1,13,4)],'only failed compatibility relation',conflicts)
    need(n-13==340 and n-18==335 and n-30==323,'early exchange')
    need(n-286==67 and n-334==19,'tail repair')
    print('PASS: n353 full integer cover cheaper by 5884/1074645; only conflict (1,13), gcd4')



def filtered_cover_gap():
    n=3771
    selected,owners=scan(n)
    D=deadlines(n)
    B=set(selected)-{0,n-1}
    need({110,184}<=B,'filtered gap: removed rows selected')
    need(not ({82,3248,3560}&B),'filtered gap: added slots rejected')
    Y=(B-{110,184})|{82,3248,3560}
    need(all(gcd(n,c)==1 and all(c<=D[p] for p in factors(n-c))
             for c in Y),'all-prime deadline slot filter')
    rows=[a for a in range(1,n-1) if gcd(n,a)==1]
    need(len(rows)==2507,'eligible row count')
    for a in rows:
        need(any(relation(n,c,a) for c in Y),'filtered gap uncovered row',a)
    conflicts=[(b,c,gcd(n-b,n-c)) for b,c in combinations(sorted(Y),2)
               if gcd(n-b,n-c)>1]
    need(conflicts==[(20,82,31)],'filtered gap sole conflict',conflicts)
    gap=F(1,110)+F(1,184)-F(1,82)-F(1,3248)-F(1,3560)
    need(gap==F(5222831,2998543856)>0,'filtered gap exact saving')
    actual=sum((F(1,a) for a in B),F(0))
    cover=sum((F(1,c) for c in Y),F(0))
    need(actual-cover==gap,'filtered gap full objective comparison')
    need([D[p] for p in (7,17,31,211,523)]==[110,184,2810,3560,3248],
         'filtered gap deadlines')
    need([owners[p] for p in (7,17,31,211,523)]==[110,184,20,184,110],
         'filtered gap true owners')
    print('PASS: n3771 every deadline slot filter and all 2507 rows covered;')
    print('      cheaper by 5222831/2998543856; sole conflict (20,82), gcd31')

def main():
    cover_gap()
    filtered_cover_gap()
    for n in range(2,354):
        certificate(n)
    certificate(619)
    _,charges353,penalties353=certificate(353)
    need(penalties353=={(1,13):F(7,585)},'n353 unique conflict penalty')
    need(charges353[1]==F(592,585),'n353 repaired first-row charge')
    B,charges,penalties=certificate(2)
    need(not B and not charges and not penalties,'empty nonterminal boundary')
    print('PASS: exact backward conflict-dual certificates n=2..353 and n619')
    print('Every capacity and conflict checked; objective equals genuine nonterminal mass')
    print('Construction uses actual history; no uniform asymptotic estimate claimed')


if __name__=='__main__':
    main()
