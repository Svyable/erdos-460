"""Finite controls for UpperBand.lean and the two-variable sieve input."""
from math import gcd, isqrt
from fractions import Fraction
from itertools import combinations

def check(ok, context):
    if not ok:
        raise ValueError(context)

def least(m):
    return next((p for p in range(2,isqrt(m)+1) if m%p == 0), m)

def scan(n, anchor):
    prior = [n] if anchor else []
    result = set()
    for m in range(n-1,0,-1):
        if all(gcd(m,b)==1 for b in prior):
            prior.append(m)
            result.add(m)
    return result

def weight(n, marks):
    return sum((Fraction(1,n-m) for m in marks), Fraction())

def audit(n, A, L, D, F, greedy=True):
    block = {m for m in range(1,n) if L<=n-m<=D}
    deep = {m for m in block if m==1 or least(m)>F*(n-m)}
    selected = A & block
    fringe = selected - deep
    if greedy:
        check(deep<=selected and weight(n,selected)==weight(n,deep)+weight(n,fringe),
              (n,A,L,D,F))
    primes = set()
    for m in fringe:
        p=least(m)
        a=n-m
        j=a//p
        k=n//p-j
        check(m==p*k and (k==1 or least(k)>=p) and p not in primes,(n,m,p,j))
        check(p<=F*a and a==n%p+j*p,(n,m,a,p))
        primes.add(p)
    return deep,fringe

def check_intervals():
    # Exact half-open discrepancy input, including noncoprime d,e and wraparound.
    count=0
    for n in (30,210,2310):
        for d in range(1,7):
            for e in range(1,8):
                for v in range(1,12):
                    x=Fraction(n,d*v)
                    for j in range(5):
                        for l,r in [(0,1),(0,Fraction(1,2)),(Fraction(1,2),1)]:
                            t=x/e
                            r0=j%e
                            left=(int(x)%e==r0 and l<=x-int(x)<r)
                            right=(r0+l)/Fraction(e)<=t-int(t)<(r0+r)/Fraction(e)
                            check(left==right,(n,d,e,v,j,l,r))
                            count+=1
    return count

def check_budget():
    events = [0, 0, 0]
    for n in range(2,151):
        primes=[p for p in range(2,n) if least(p)==p]
        pool=sum((Fraction(1,p) for p in primes),Fraction())
        for L,D,F,B,J in ((1,n-1,1,2,1),(2,n-1,2,3,4),(7,n//2,3,5,3),(3,2,2,0,1)):
            rows=set()
            exact=Fraction()
            for p in primes:
                if p<=B:
                    continue
                for j in range(J):
                    m=p*max(0,n//p-j)
                    a=n-m
                    if 1<m<n and L<=a<=D and least(m)==p and p<=F*a:
                        check(m not in rows and a//p==j,('repeat',n,m,p,j))
                        rows.add(m)
                        exact+=Fraction(1,a)
            direct={m for m in range(2,n) if L<=n-m<=D and
                    B<least(m)<=F*(n-m) and n-m<J*least(m)}
            check(rows==direct and exact==weight(n,direct), ('cofactors',n,L,D))
            for anchor in (False,True):
                A=scan(n,anchor)
                _,fringe=audit(n,A,L,D,F)
                tags=[set(),set(),set()]
                for m in fringe:
                    p=least(m)
                    i=0 if p<=B else (1 if n-m>=J*p else 2)
                    events[i]+=1
                    tags[i].add(m)
                for group,bill in zip(tags,(Fraction(B,L),pool/J,exact)):
                    check(weight(n,group)<=bill,('cost',n,anchor,group,bill))
                check(weight(n,fringe)<=Fraction(B,L)+pool/J+exact, ('total',n,L))
    check(all(events), 'empty cases')
    print('PASS, small / late / row captures',events)

def check_cells():
    from math import lcm
    labels=[(d,e) for d in [1,2,3,6] for e in [1,2,3,6]]
    w={s: Fraction((-1)**(s[0]+s[1]),s[0]*s[1]) for s in labels}
    trials=0
    actual=0
    for n in (30,210,2310):
        for j in range(3):
            X=range(1,min(n//(j+1)+1,100))
            def hit(b,s):
                return b%s[0]==0 and (n//b-j)%s[1]==0
            direct=sum(sum(w[s] for s in labels if hit(b,s))**2 for b in X)
            expanded=sum(w[s]*w[t]*sum(hit(b,(lcm(s[0],t[0]),lcm(s[1],t[1]))) for b in X)
                         for s in labels for t in labels)
            target=sum(gcd(b,6)==gcd(n//b-j,6)==1 for b in X)
            check(target<=direct==expanded,('cell expansion',n,j))
            # Check the exact target used by row_cell_bound, allowing squares.
            block=[b for b in X if b>6]
            matches=[]
            for b in block:
                m=b*(n//b-j)
                if 1<m<n and least(m)==b and b<=5*(n-m):
                    matches.append(b)
                    check([s for s in labels if hit(b,s)]==[(1,1)],('row hit',n,j,b))
            upper=sum(sum(w[s] for s in labels if hit(b,s))**2 for b in block)
            check(len(matches)<=upper,('row majorant',n,j))
            actual+=len(matches)
            trials+=1
    check(actual>0,'empty row sample')
    print('PASS, actual row targets',actual)
    print('PASS, signed two-coordinate square and lcm expansion',trials)

def check_strict_core():
    trials=0
    saw_square=saw_low=saw_deep=saw_remainder=False
    for n in range(1,301):
        D=isqrt(n-1)
        for anchor in (True,False):
            A=scan(n,anchor)
            for Y in (0,1,3,D,D+1):
                middle={m for m in A if Y<n-m and (n-m)**2<n}
                for L in (Y+1,max(Y+1,D),max(Y+1,D+1)):
                    for F in (1,3):
                        low={m for m in middle if n-m<L}
                        deep,rem=audit(n,A,L,D,F)
                        check(middle==low|deep|rem and
                              len(middle)==len(low)+len(deep)+len(rem),('strict',n,Y,L,F))
                        if n==(D+1)**2 and n-(D+1) in A and Y<D+1:
                            check(n-(D+1) not in middle,('square included',n))
                            saw_square=True
                        saw_low|=bool(low)
                        saw_deep|=bool(deep)
                        saw_remainder|=bool(rem)
                        trials+=1
    check(saw_square and saw_low and saw_deep and saw_remainder,'empty strict control')
    print('PASS, strict three-part decompositions',trials)

def main():
    check_strict_core()
    check_cells()
    check_budget()
    for n in range(1,301):
        for b in (False,True):
            A=scan(n,b)
            for L,D in ((1,n-1),(2,isqrt(n-1)),(7,7),(8,7)):
                for F in (1,2,3,10):
                    audit(n,A,L,D,F)
    for n in range(2,12):
        for r in range(n):
            for group in combinations(range(1,n),r):
                if all(gcd(x,y)==1 for x,y in combinations(group,2)):
                    audit(n,set(group),1,n-1,3,False)
    check(169 in scan(210,True) and 169//least(169)==least(169), 'square')
    check(21 not in audit(22,scan(22,True),1,1,3)[0], 'equality')
    check(1 in audit(30,scan(30,True),29,29,100)[0], 'unit')
    check(least(6)==least(10)==2 and gcd(6,10)>1,'nonadmissible collision')
    check(2 in scan(4,False) and 2 not in scan(4,True), "anchor")
    print('PASS, both scans through 300, admissible subsets through 11,',
          check_intervals(),'floor-interval controls')
if __name__=='__main__':
    main()
