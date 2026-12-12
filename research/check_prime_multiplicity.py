"""Independent exact-rational checks from literal anchored gcd scans."""
from fractions import Fraction
from math import gcd

def require(condition, detail):
    if not condition:
        raise AssertionError(detail)

def factors(n):
    result = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            result.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        result.append(n)
    return result

def scan(n):
    selected = [0]
    for d in range(1, n):
        if all(gcd(n-d, n-b) == 1 for b in selected):
            selected.append(d)
    owner = {}
    for b in selected:
        for q in factors(n-b):
            require(q not in owner, ("duplicate acquisition", n,b,q))
            owner[q] = b
    return selected, owner

def main():
    checks = nonempty = repeated_owner = 0
    for n in range(2, 401):
        selected, tau = scan(n)
        primes = [p for p in range(2,n+1) if factors(p) == [p]]
        for R,Z in ((1,1),(2,3),(5,5)):
            J = 8
            groups = {}
            for p in primes:
                for j in range(min(J,n//p)):
                    d, c = n % p+j*p, n//p-j
                    for q in factors(c):
                        if (q != p and q > Z and 0 < tau.get(q,n) < d
                                and R*q < p):
                            groups.setdefault(q,[]).append((p,j))
            if groups:
                nonempty += 1
            if len({tau[q] for q in groups}) < len(groups):
                repeated_owner += 1
            mass = lambda rs: sum((Fraction(p.bit_length()-1,p) for p,j in rs),Fraction())
            total = sum(map(mass,groups.values()), Fraction())
            for K in (0,1,2,5):
                capped = sum((mass(rs[:K]) for rs in groups.values()),Fraction())
                bound = 8*K*(n.bit_length()-1)
                require(R*capped <= bound, ("label cap",n,R,Z,K))
                heavy = sum((mass(rs) for rs in groups.values() if len(rs)>K),Fraction())
                require(R*total <= bound+R*heavy, ("residual",n,R,Z,K))
                checks += 1
            for q,rs in groups.items():
                if q > J:
                    require(len({p for p,j in rs}) == len(rs),
                            ("target projection collision",n,q,rs))
    require(nonempty>0 and repeated_owner>0, ("empty test",nonempty,repeated_owner))
    _,tau = scan(13)
    require(tau[2] == 1 and 13%5 == 3 and 13//5 == 2, "literal repeat fixture")
    require(61*Fraction(2,5) > 8*((13).bit_length()-1), "multiplicity falsifier")
    _,tau43 = scan(43)
    require(tau43[2] == tau43[3] == 1, "different labels sharing one owner")
    require(43%5>1 and (43//5)%2==0 and 43%11>1 and (43//11)%3==0,
            "two actual legal tickets at one owner")
    print({"endpoints":399,"global_checks":checks,"nonempty_graphs":nonempty,
           "graphs_with_multiple_labels_at_one_owner":repeated_owner,
           "same_target_projection":"PASS","multiplicity_negative_control":"PASS",
           "shared_owner_positive_control":"PASS"})
if __name__ == "__main__":
    main()
