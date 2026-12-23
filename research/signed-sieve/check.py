"""Exact-rational replay: enumerate original gcd events in complete CRT periods.
Regression evidence only; explicit exceptions also run under python -O.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm, prod

def require(ok, message):
    if not ok:
        raise AssertionError(message)

def subsets(items):
    items = tuple(items)
    return [frozenset(s) for k in range(len(items)+1) for s in combinations(items,k)]

def mass(primes):
    return prod((Q(p-1,p) for p in primes), start=Q(1))

def correlation(primes, gap):
    return prod((Q(p*(p-2),(p-1)**2)+(Q(p,(p-1)**2) if gap%p==0 else 0)
                 for p in primes), start=Q(1))

def coefficients(primes):
    primes=frozenset(primes)
    return {prod(chosen):prod((Q(p,(p-1)**2) if p in chosen else
                              Q(p*(p-2),(p-1)**2) for p in primes),start=Q(1))
            for chosen in subsets(primes)}

def oracle(offsets,cutoffs,weights):
    require(len(offsets)==len(cutoffs)==len(weights),"oracle dimensions")
    period=prod(frozenset().union(*cutoffs))
    moduli=[prod(ps) for ps in cutoffs]
    den=lcm(*(w.denominator for w in weights))
    nums=[w.numerator*(den//w.denominator) for w in weights]
    hist=Counter()
    for n in range(period):
        value=sum(w for a,m,w in zip(offsets,moduli,nums) if gcd(n-a,m)==1)
        hist[value]+=1
    mean=Q(sum(v*c for v,c in hist.items()),period*den)
    second=Q(sum(v*v*c for v,c in hist.items()),period*den*den)
    return mean,second-mean*mean,Q(hist.get(0,0),period)

def check_nested(offsets,cutoffs,weights):
    require(all(b==a+1 for a,b in zip(offsets,offsets[1:])),"nonconsecutive fixture")
    require(all(a<=b for a,b in zip(cutoffs,cutoffs[1:])),"nonnested fixture")
    masses=[mass(ps) for ps in cutoffs]
    effective=[w*v for w,v in zip(weights,masses)]
    require(all(w>=0 for w in weights),"negative weight")
    require(all(a>=b for a,b in zip(effective,effective[1:])),"effective weights increased")
    mean,var,zero=oracle(offsets,cutoffs,weights)
    diag=sum((w*w*v*(1-v) for w,v in zip(weights,masses)),Q())
    require(mean==sum(effective,Q()),"first moment disagrees with gcd enumeration")
    cov=sum((effective[i]*effective[j]*(correlation(cutoffs[i],offsets[j]-offsets[i])-1)
             for i in range(len(offsets)) for j in range(i+1,len(offsets))),Q())
    require(var==diag+2*cov,"covariance disagrees with gcd enumeration")
    require(var<=diag,"signed-row variance inequality")
    if mean>0:
        require(zero<=diag/(mean*mean+diag),"second-moment zero bound")

def prefix_regressions():
    count=0
    for primes in subsets((2,3,5,7)):
        coeff=coefficients(primes)
        require(all(c>=0 for c in coeff.values()),"negative coefficient")
        require(sum((c/q for q,c in coeff.items()),Q())==1,"normalization")
        if 2 in primes:
            require(all(c==0 for q,c in coeff.items() if q%2),"prime-two boundary")
        running=Q()
        for h in range(2*prod(primes)+2):
            if h:
                running+=correlation(primes,h)-1
            defect=sum((c*Q(h%q,q) for q,c in coeff.items()),Q())
            require(running==-defect and running<=0,"exact prefix defect")
            count+=1
    return count

def nested_regressions():
    count=0
    length=4
    for entry in product(range(length+1),repeat=3):
        cutoffs=[frozenset(p for p,start in zip((2,3,5),entry) if start<=i)
                 for i in range(length)]
        masses=[mass(ps) for ps in cutoffs]
        for start in (0,11):
            offsets=list(range(start,start+length))
            families=[[Q(1)]*length,[Q(1,a+1) for a in offsets],
                      [Q(1),Q(1),Q(0),Q(0)],[1/v for v in masses]]
            for weights in families:
                check_nested(offsets,cutoffs,weights)
                count+=1
    return count

def actual_rough_regressions():
    count=0
    for upper in range(1,13):
        for lower in range(1,upper+1):
            offsets=list(range(lower,upper+1))
            cutoffs=[frozenset(p for p in (2,3,5,7,11) if p<=a) for a in offsets]
            check_nested(offsets,cutoffs,[Q(1,a) for a in offsets])
            count+=1
    return count

def witness_regressions():
    count=0
    for primes in subsets((2,3,5,7)):
        alpha=mass(primes)
        for step in (1,2,3,5,7,30):
            if gcd(step,prod(primes))!=1:
                continue
            for length in range(1,10):
                mean,var,zero=oracle([17+step*i for i in range(length)],
                                     [primes]*length,[Q(1)]*length)
                require(mean==length*alpha,"witness mean")
                require(var<=length*alpha*(1-alpha),"witness variance")
                require(zero<=(1-alpha)/(length*alpha+1-alpha),"witness zero bound")
                count+=1
    return count

def falsifiers():
    _,var,zero=oracle([0,2],[{2},{2}],[Q(1),Q(1)])
    require((var,zero)==(Q(1),Q(1,2)),"sparse parity fixture")
    require(var>Q(1,2),"missing offset falsifier")
    require(zero>Q(1,3),"noncoprime step falsifier")
    weights=[Q(1),Q(1,4),Q(1)]
    _,var,_=oracle([0,1,2],[{2}]*3,weights)
    diag=sum((w*w/4 for w in weights),Q())
    require((var,diag)==(Q(49,64),Q(33,64)) and var>diag,"monotonicity falsifier")
    cutoffs=[{2},{3},{2}]
    weights=[Q(1),Q(3,4),Q(1)]
    require([w*mass(ps) for w,ps in zip(weights,cutoffs)]==[Q(1,2)]*3,
            "nonnested effective weights")
    _,var,_=oracle([0,1,2],cutoffs,weights)
    diag=sum((w*w*mass(ps)*(1-mass(ps)) for w,ps in zip(weights,cutoffs)),Q())
    require((var,diag)==(Q(9,8),Q(5,8)) and var>diag,"nested cutoff falsifier")
    bad=sum((correlation((2,4),h)-1 for h in range(1,5)),Q())
    require(bad==Q(4,9) and bad>0,"noncoprime modulus falsifier")
    return 5

def integer_witness_regressions():
    counts=[sum(gcd(n+j,30)==1 for j in range(6)) for n in range(30)]
    K,S,T=len(counts),sum(counts),sum(w*w for w in counts)
    require((K,S,T)==(30,48,84),"complete modulo-30 raw moments")
    require(T-3*S+2*K==0 and all(w in (1,2) for w in counts),
            "integer two-root positive fixture")
    boundary=[0,1,2]
    require(sum((w-1)*(w-2) for w in boundary)==2 and 0 in boundary,
            "strict moment threshold cannot be weakened")
    nonintegers=[Q(0)]+[Q(3,2)]*8
    require(sum(((w-1)*(w-2) for w in nonintegers),Q())==0 and 0 in nonintegers,
            "integrality cannot be dropped")
    require(sum(gcd(114+j,30)==1 for j in range(6))==1
            and sum(gcd(114+j,210)==1 for j in range(6))==0,
            "truncated primes cannot certify the complete witness system")
    coefficients=[(1,Q(2)),(2,Q(-2))]
    require(sum((c/q for q,c in coefficients),Q())==1
            and sum((c for q,c in coefficients if 1%q==0),Q())-1==1,
            "coefficient positivity cannot be dropped")
    return 5

if __name__=="__main__":
    counts={"exact prefix defects":prefix_regressions(),
            "nested CRT distributions":nested_regressions(),
            "actual rough harmonic tails":actual_rough_regressions(),
            "coprime-step witness distributions":witness_regressions(),
            "hypothesis-removal falsifiers":falsifiers(),
            "integer witness and coefficient fixtures":integer_witness_regressions()}
    for label,count in counts.items():
        print(f"PASS: {count} {label}")
    print("Finite tests do not certify pointwise divergence or mathematical priority.")
