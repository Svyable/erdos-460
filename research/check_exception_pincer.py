"""Exact rational independent checks of the weighted pincer."""
from fractions import Fraction as Q
from math import gcd, factorial, isqrt, prod
from random import Random

def primes(D):
    return [p for p in range(2, D+1) if all(p%q for q in range(2,isqrt(p)+1))]

def run():
    rng=Random(460)
    checks=0
    for _ in range(5000):
        n=rng.randint(3,10000)
        D=rng.randint(2,min(160,n-1))
        s=rng.randint(1,D)
        ps=primes(D)
        E={p for p in ps if (n-s)%p}
        R=sum((Q(1,a) for a in range(s+1,D+1)
               if all((n-a)%p for p in ps if p<=a)),Q(0))
        cap=prod(Q(p,p-1) for p in E)
        if R>cap:
            raise RuntimeError((n,s,D,R,cap))
        Y=rng.randint(2,20)
        P=[p for p in ps if p>=Y]
        K=0
        while (n-s)>Y**K:
            K+=1
        lower=sum((Q(1,p) for p in P),Q(0))-Q(K,Y)
        actual=sum((Q(1,p) for p in P if p in E),Q(0))
        if actual < lower:
            raise RuntimeError((n,s,D,Y,K,lower,actual))
        checks += 2
    for D in range(2,201):
        n=factorial(D+1)
        selected=[]
        for a in range(1,D+1):
            if gcd(n,n-a)==1 and all(gcd(n-a,n-b)==1 for b in selected):
                selected.append(a)
        E={p for p in primes(D) if (n-2)%p}
        if selected != [1] or E != set(primes(D))-{2}:
            raise RuntimeError((D,selected,E))
        checks += 1
    for n in range(10,410):
        s=n%2
        D=n-s-1
        ps=primes(D)
        selected=[]
        for a in range(1,n):
            if gcd(n,n-a)==1 and all(gcd(n-a,n-b)==1 for b in selected):
                selected.append(a)
        source={p for p in ps if p>=5 and (n-s)%p}
        near=set()
        for b in [0]+selected:
            for q in source|{3}:
                if (n-b)%q==0:
                    near.update(b+2*j*q-s for j in range(1,7))
        distant={p for p in source if s+p not in selected and p not in near}
        fibers={}
        all_blockers={}
        for p in distant:
            blockers=[(b,q) for b in [0]+selected if b<s+p
                      for q in ps if (n-b)%q==0 and (n-s-p)%q==0]
            if not blockers or any(q not in source|{3} or s+p-b<14*q
                                   for b,q in blockers):
                raise RuntimeError((n,p,blockers))
            all_blockers[p]=blockers
            for _,q in blockers:
                fibers.setdefault(q,set()).add(p)
        for X in range(2,D+1,4):
            shell_total=sum((Q(1,s+p) for p in distant if X<p and 2*p<=3*X),Q(0))
            shell_bill=Q(11,28)*sum((Q(1,q) for q in source|{3} if 7*q<=X),Q(0))
            if shell_total>shell_bill:
                raise RuntimeError((n,X,shell_total,shell_bill))
            checks += 1
            for q, pp in fibers.items():
                shell={p for p in pp if X<p and 2*p<=3*X}
                if not shell:
                    continue
                w=sum((Q(1,s+p) for p in shell),Q(0))
                if 7*q>X or len(shell)>X//(4*q)+1 or w>Q(11,28*q):
                    raise RuntimeError((n,s,X,q,shell,w))
                checks += 1
        Y=5
        K=0
        while n-s>Y**K:
            K+=1
        primeweight=sum((Q(1,p) for p in ps if p>=Y),Q(0))
        full=sum((Q(1,a) for a in selected),Q(0))
        far=sum((Q(1,s+p) for p in distant),Q(0))
        K0=n.bit_length()
        H=sum((Q(1,a) for a in range(1,s+D+1)),Q(0))
        for L in (1,2,4,8,K0**3):
            large={p for p,bs in all_blockers.items() if any(q>=L*(b+1) for b,q in bs)}
            w=sum((Q(1,s+p) for p in large),Q(0))
            if w>Q(K0,L)*H*(1+full):
                raise RuntimeError((n,L,w))
            checks += 1
        if (primeweight-Q(K,Y))/100-full-102>far:
            raise RuntimeError((n,far))
        checks += 1
    for D in range(1,401):
        ps=primes(D)
        H=sum((Q(1,a) for a in range(1,D+1)),Q(0))
        factor=prod(Q(p,p-1) for p in ps)
        if H>factor:
            raise RuntimeError((D,H,factor))
        Y=1+D//3
        small=prod(Q(p,p-1) for p in ps if p<=Y)
        if small**2>4*(Y+1):
            raise RuntimeError((Y,small))
        checks += 2
    print(f"{checks:,} exact checks passed")
if __name__=="__main__":
    run()
