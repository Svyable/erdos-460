"""Finite regressions only. Every assertion runs under python -O, too."""
from fractions import Fraction
from math import gcd, prod

def check(test, context):
    if not test:
        raise RuntimeError(context)

def primes(n):
    return [p for p in range(2, n+1) if all(p % j for j in range(2, p))]

def scan(n):
    earlier = [n]
    full, rough = [], []
    for a in range(1,n):
        x = n-a
        if all(gcd(x,y)==1 for y in earlier):
            earlier.append(x)
            full.append(a)
            if all(x%j for j in range(2,a+1)):
                rough.append(a)
    return full, rough

def weight(s):
    return sum((Fraction(1,a) for a in s), Fraction(0))

def main():
    cap = 400
    ps = primes(cap)
    rows = [scan(n) for n in range(cap+1)]
    check(rows[0]==rows[1]==([],[]), 'empty')
    check(rows[2]==([1],[1]), 'unit')
    check(rows[6]==([1,5],[1,5]), 'anchor at six')
    check(2 not in rows[4][1], 'small prime equality')
    ws = []
    for n,(f,r) in enumerate(rows):
        g = [a for a in range(1,n) if all((n-a)%p for p in ps if p<=a)]
        check(r==g, (n,r,g))
        check(weight(r)<=weight(f), n)
        ws.append(weight(r))
    counts = [0,0,0]
    for D in range(0,11):
        P = prod(primes(D))
        pre = [weight(a for a in range(1,D+1)
                      if all((n-a)%p for p in primes(a))) for n in range(P)]
        for n in range(D+1,cap+1):
            check(pre[n%P]<=ws[n],(D,n))
            counts[0]+=1
        for T in [Fraction(0), Fraction(1), Fraction(4,3), Fraction(3,2)]:
            B = {i for i,x in enumerate(pre) if x<=T}
            for a in range(10):
                for q in range(1,33):
                    period = P//gcd(P,q)
                    seen = set()
                    for j in range(2*period+1):
                        key = j//period,(a+q*j)%P
                        check(key not in seen,(D,a,q,j))
                        seen.add(key)
                        counts[1]+=1
                    for N in [0,1,2,5,10,(cap-a)//q+1]:
                        hit = sum(ws[a+q*j]<=T for j in range(N))
                        check(hit <= D+1+(N//period+1)*len(B),(D,T,a,q,N))
                        counts[2]+=1
    print('PASS',len(rows),'anchored scans,',counts[0],'prefix comparisons,',
          counts[1],'residue keys,',counts[2],'progression bounds')

if __name__=='__main__':
    main()
