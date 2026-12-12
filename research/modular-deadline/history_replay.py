"""Exact finite replay. No asymptotic claim.
Completeness: each prime p<n with p not dividing n is demanded at n-p.
An admissible cover therefore owns each such prime exactly once. Rough
rows and anchor fix some owners. Every remaining owner has nonempty
prime support and c<=D[p] for every p in it, so remaining supports
partition the residual prime universe. The DFS enumerates all partitions.
There are no optional undemanded primes or prime-free nonterminal rows.
"""
from fractions import Fraction
from itertools import combinations
from math import gcd
from replay import deadlines, factors, need, scan


def rough(n):
    return tuple(a for a in range(1,n) if all(p>a for p in factors(n-a)))


def valid(n,F):
    return (0 in F and set(F)<=set(range(n)) and set(rough(n))<=set(F)
            and all(gcd(n-a,n-b)==1 for a,b in combinations(F,2))
            and all(any(0<c<=d and (n-c)%p==0 for c in F)
                    for p,d in deadlines(n).items()))


def covers(n):
    D=deadlines(n)
    R=rough(n)
    used=set(factors(n))
    for a in R:
        used.update(factors(n-a))
    primes=sorted(set(D)-used)
    pos={p:i for i,p in enumerate(primes)}
    rows=[]
    for a in range(1,n-1):
        ps=factors(n-a)
        if all(p in pos and a<=D[p] for p in ps):
            mask=sum(1<<pos[p] for p in ps)
            need(mask>0,n,a)
            rows.append((a,mask))
    byprime=[[r for r in rows if r[1]&(1<<i)] for i in range(len(primes))]
    def dfs(rem,chosen):
        if rem==0:
            yield tuple(sorted((0,*R,*chosen)))
            return
        opts=min(([r for r in byprime[i] if r[1]&rem==r[1]]
                  for i in range(len(primes)) if rem&(1<<i)),key=len)
        for a,mask in opts:
            yield from dfs(rem^mask,(*chosen,a))
    yield from dfs((1<<len(primes))-1,())


def uncovered(n,F):
    return tuple(a for a in range(1,n-1) if gcd(n,a)==1
                 and not any(0<c<=a and gcd(n-a,n-c)>1 for c in F))


def first_dual(limit):
    for n in range(2,limit+1):
        B=scan(n)[0]
        for c in range(1,n-1):
            if gcd(n,c)!=1:
                continue
            hits=tuple(a for a in B if c<=a<n-1 and gcd(n-a,n-c)>1)
            gap=sum((Fraction(1,a) for a in hits),Fraction(0))-Fraction(1,c)
            if gap>0:
                return n,c,hits,gap
    return None


def main():
    for n in range(2,44):
        B=tuple(scan(n)[0])
        C=set(covers(n))
        need(C=={B},'earlier alternative',n,C,B)
        need(valid(n,B),'invalid genuine history',n)
    B=(0,1,3,5,7,9,13,15,21,25,27,43)
    F=(0,1,3,5,7,13,15,19,21,25,27,37,43)
    need(tuple(scan(44)[0])==B,'genuine n44')
    C=set(covers(44))
    need(B in C and F in C and all(valid(44,A) for A in C),'n44 covers',C)
    need(uncovered(44,F)==(9,),'missing cover clause')
    need(deadlines(44)[5]==19 and deadlines(44)[7]==37,'deadlines')
    need(Fraction(1,9)-Fraction(1,19)-Fraction(1,37)==Fraction(199,6327),'weight')
    need(scan(2)[0]==[0,1] and tuple(covers(2))==((0,1),),'boundary')
    need(first_dual(185)==(185,31,(52,64),Fraction(67,25792)),'canonical dual')
    own=scan(185)[1]
    need((own[2],own[7],own[11])==(1,52,64),'owners n185')
    print('PASS: exhaustive static-cover enumeration n=2..43 unique genuine history')
    print('PASS: n44 fake covers all singleton demands but misses row9; weight gain199/6327')
    print('genuine n44:',B)
    print('fake n44:',F)
    print('PASS: first canonical row-dual falsifier n185,c31,hits52,64,excess67/25792')
    print('PASS: terminal and smallest-endpoint boundaries; no asymptotic claim')


if __name__=='__main__':
    main()
