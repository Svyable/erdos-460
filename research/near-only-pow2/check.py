"""Exact modular-gcd replay at genuine power-of-two endpoints.

Never materialize 2**E for large E. Every gcd against an earlier mark
reduces to gcd(2**E-d,d-b), which is evaluated with modular exponentiation.
A blocking prime is <=d-b, so scanning primes <=D is complete for witnesses.
"""
from fractions import Fraction
from math import factorial, gcd, isqrt, lcm


def require(ok, msg):
    if not ok:
        raise AssertionError(msg)


def primes(D):
    return [p for p in range(2,D+1)
            if all(p%q for q in range(2,isqrt(p)+1))]


def scan(E,D):
    out=[0]
    for d in range(1,D+1):
        if all(gcd((pow(2,E,d-b)-d)%(d-b),d-b)==1 for b in out):
            out.append(d)
    return out


def direct(E,D):
    n=2**E
    out=[0]
    for d in range(1,min(D,n-1)+1):
        if all(gcd(n-d,n-b)==1 for b in out):
            out.append(d)
    return out


def weight(ds):
    return sum((Fraction(1,d) for d in ds),Fraction())


def run():
    cases=bits=rows=far_controls=0
    for D in [3,5,7,8,11,17,25,41,64,100,128,200,256]:
        ps=primes(D)
        for N in [0,1,17,10**6]:
            E=factorial(D)*(D*D+N+D+1)
            require(E>D*D and E>N and E>D,("height",D,N))
            require(all(pow(2,E,p)==1 for p in ps if p!=2),("wheel",D,N))
            S=scan(E,D)
            expect=[0,1]+[1+2**k for k in range(1,D.bit_length()+1) if 1+2**k<=D]
            require(S==expect,("selection",D,N,S))
            require(weight(S[1:])<=2,("prefix",D,N))
            target=[]
            for p in ps:
                a=1+2*p
                if p<5 or a>D:
                    continue
                require(a not in S and a%2==1,("eligible reject",D,p))
                small=[q for q in ps if pow(2,E,q)==a%q]
                require(small==[p],("quarter rough",D,p,small))
                witnesses=[(b,q) for b in S if 0<b<a
                           for q in ps if pow(2,E,q)==a%q==b%q]
                require(witnesses==[(1,p)],("unique witness",D,p,witnesses))
                require(a==1+2*p and 2<a and a>=8,("range",a))
                require(all((q.bit_length()-1)*a<E*b for b,q in witnesses),
                        ("all near",D,p))
                target.append(a)
                rows+=1
            require(weight(target)>=sum((Fraction(1,p) for p in ps
                    if p>=5 and 1+2*p<=D),Fraction())/3,("lower",D))
            cases+=1; bits+=D
    # Direct integer controls at exponents small enough to materialize.
    for D in range(3,13):
        E=lcm(*(p-1 for p in primes(D) if p!=2))
        for k in (1,2,3,4):
            e=E*k
            if 2**e>D:
                require(scan(e,D)==direct(e,D),("direct",D,e))
                far_controls+=1
    # A real far row exists if the height hypothesis is dropped.
    E,D=4,13
    S=direct(E,D)
    require(1 in S and 11 not in S and (2**E-1)%5==0
            and (5 .bit_length()-1)*11>=E, "far negative control")
    print(f"PASS {cases} pure-power endpoints; {bits} strict bits; "
          f"{rows} unique near-only rows; {far_controls} direct controls")


if __name__=="__main__":
    run()
