from math import lcm

def least(n):
    return next((i for i in range(2,101) if n%i==0),101)
cases=0
for D in range(1,101):
    m=lcm(*(i for i in range(1,D+1) if i%3))
    for r in [1,2]:
        n=m*(3*101+r)
        for a in range(1,D+1):
            q=least(n-a)
            for p in range(5,a+1):
                actual=q==p
                pred=a%3!=n%3 and p%3!=0 and a%p==0 and all(a%i for i in range(2,p) if i%3)
                assert actual==pred
                if a<p*p:
                    assert actual==(least(p)==p and a%3!=n%3 and a in [p*3**j for j in range(6)])
                cases+=1
print('wheel',cases)
