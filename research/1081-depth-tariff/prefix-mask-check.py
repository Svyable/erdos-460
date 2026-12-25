from fractions import Fraction as F
from math import gcd
P=(2,3,5,7,11,13)
CUTS={True:(2,5,17,23,35,67),False:(2,3,18,24,36,68)}
def pref(n,t,b):
    s=[0] if b else []
    for a in range(1,t+1):
        if a==1 or all(gcd(n-a,a-z)==1 for z in s):
            s.append(a)
    return s

def check(b):
    M=1
    total=F(379,200)
    for p,L in zip(P,CUTS[b]):
        prev=M
        M*=p
        mask=[n%p not in pref(n,n%p,b) for n in range(M)]
        owners=[m for m in range(0,M,p) if gcd(m,prev)==1]
        k=len(owners)
        oldL=M//k
        old=F(1,oldL)+sum((F(k,M*d) for d in range(p,oldL)),F(0))
        cs=[sum(mask[(m+d)%M] for m in owners) for d in range(p,L)]
        row=F(sum(mask),M*L)+sum((F(c,M*d) for d,c in zip(range(p,L),cs)),F(0))
        total+=row-old
        print(b,p,M,sum(mask),k,L,oldL,cs,row,old)
        for n in range(p+1,1001):
            r=n%p
            if mask[n%M] != (r not in pref(n,r,b)):
                raise ValueError("prefix mask mismatch")
            if any(a>=p and (n-a)%p==0 for a in pref(n,n-1,b)) and not mask[n%M]:
                raise ValueError("spent prime reached")
    return total
if __name__=="__main__":
    a,u=check(True),check(False)
    print(a,u)
    if not (a==F(53834991987482780255177546971411,56636495082945700725131777448000) and u==F(39275105615169657542647061393,30190029361911354331093698000) and a<F(24,25) and u<F(131,100)):
        raise ValueError("exact bound mismatch")
    if not (2 not in pref(6,5,True) and 2 in pref(6,5,False)):
        raise ValueError("anchor mutation did not bite")
