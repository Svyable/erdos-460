"""Independent exhaustive subfamily and cut checks on actual anchored histories."""
from itertools import combinations
from math import gcd, lcm

def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)

def bits(x):
    return x.bit_length()-1

def factors(x):
    return {d for d in range(2,x+1) if x%d==0 and all(d%u for u in range(2,d))}

def graph(n,J,Z,R):
    chosen=[0]
    for a in range(1,n):
        if all(gcd(n-a,n-b)==1 for b in chosen):
            chosen.append(a)
    owner={}
    for a in chosen:
        for q in factors(n-a):
            check(q not in owner,("ownership",n,q))
            owner[q]=a
    G={}
    for p in sorted(owner):
        for j in range(min(J,n//p)):
            d=n%p+j*p
            blockers={q for q in factors(n//p-j) if q!=p and q>Z
                      and 0<owner[q]<d and R*q<p}
            if blockers:
                check(all((d-owner[q])%q==0 for q in blockers),("history",n,p,j))
                G[p,j]={('p',p)}|{('q',q) for q in blockers}
    return G

def subsets(S):
    return (frozenset(t) for k in range(len(S)+1) for t in combinations(sorted(S),k))

def replay(n,G,R,A,B,D,K=None,H=None):
    W={r:n*R*(D*bits(r[0])//r[0]) for r in G}
    price=lambda v:(A if v[0]=='q' else B)*(n//v[1])*bits(v[1])
    mass=lambda L:sum(W[r] for r in L)
    cost=lambda X:sum(map(price,X))
    vertices=lambda L:set().union(*(G[r] for r in L))
    surplus=lambda L:mass(L)-cost(vertices(L))
    # Exhaustion chooses a minimum-size maximizer. Lean needs only strict descent.
    S=max(subsets(G),key=lambda T:(surplus(T),-len(T)))
    V=vertices(S)
    check(mass(G)<=mass(S)+(A+B)*n*bits(n),("loss",n))
    check(all(surplus(T)<surplus(S) for T in subsets(S) if T!=S),("strict",n))
    mixed=0
    for U in subsets(V):
        if not U:
            continue
        touched={r for r in S if G[r]&U}
        check(cost(U)<mass(touched),("cut",n,U))
        if len({v[0] for v in U})==2:
            mixed+=1
    if K is not None:
        for v in V:
            rows={r for r in S if v in G[r]}
            if v[0]=='q':
                check(len(rows)>K and len({r[0] for r in rows})==len(rows),("label",n,v))
            else:
                check(len(rows)>H,("target",n,v))
                labels=[u for r in rows for u in G[r] if u[0]=='q']
                check(len(labels)==len(set(labels)),("slots",n,v))
    return S,mixed

def main():
    G=graph(73,1,1,1)
    a,b=(11,0),(29,0)
    Q2,Q3,P11,P29=('q',2),('q',3),('p',11),('p',29)
    check(G[a]=={Q2,Q3,P11} and G[b]=={Q2,P29},'complete fixture')
    rates={Q2:36,Q3:24,P11:352*18,P29:352*8}
    check((319*bits(11)//11,319*bits(29)//29)==(87,44),'rational weights')
    def slack(U):
        return sum(w for r,w in [(a,6351),(b,3212)] if G[r]&U)-sum(rates[x] for x in U)
    check(all(slack(U)>0 for F in [{Q2,Q3},{P11,P29}] for U in subsets(F) if U),'one-sided')
    check(slack(set(rates))==351 and slack({Q3,P11})==-9,'mixed')
    check(replay(73,{a:G[a],b:G[b]},1,1,352,319)[0]=={b},'minimum surplus maximizer')
    # The rate is one step lower. The entire two-row example now survives.
    check(replay(73,{a:G[a],b:G[b]},1,1,351,319)[0]=={a,b},'perturbation')
    check(replay(2,{},1,1,1,1)==(frozenset(),0),'empty')
    tests=nonempty=mixed=slot_examples=trimmed=0
    for n in range(2,261):
        for J,Z,R in [(1,1,1),(2,2,1),(4,4,2)]:
            E=graph(n,J,Z,R)
            # Limit the size of the exhaustive row subset search, preserve all of its edges.
            E={r:E[r] for r in sorted(E)[:7]}
            if not E:
                continue
            D=lcm(*(r[0] for r in E))
            for K,H in [(0,0),(1,0),(0,1),(1,1),(2,2)]:
                S,c=replay(n,E,R,K*8*D,H*2*R*D,D,K,H)
                nonempty+=bool(S)
                trimmed+=0<len(S)<len(E)
                slot_examples+=bool(S) and H>0
                tests+=1
            S,c=replay(n,E,R,max(1,D//8),max(1,D//4),D)
            mixed+=c
    check(tests>0 and mixed>0 and nonempty>0 and slot_examples>0,'coverage')
    print('PASS actual n=73 mixed deficit 9, total slack 351, perturbation 351, empty input')
    print('budget tests',tests,'nonempty',nonempty,'proper nonempty',trimmed,
          'positive slot threshold',slot_examples,'mixed free-rate cuts',mixed)
if __name__=='__main__':
    main()
