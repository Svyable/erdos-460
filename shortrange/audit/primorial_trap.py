import numpy as np, math, random, sys
N=10**10; R=10**5
def primes_upto(m):
    s=np.ones(m+1,bool); s[:2]=False
    for i in range(2,int(m**.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]
P=primes_upto(R)
def rough_mask(n):
    # a in [1,R]; x = n-a in [n-R, n-1]; lpf(x) > a ?
    lo=n-R
    spf=np.full(R,np.iinfo(np.int64).max,np.int64)  # index i -> x=lo+i
    for p in P:
        st=(-lo)%p
        idx=np.arange(st,R,p)
        m=spf[idx]>p
        spf[idx[m]]=p
    a=n-(lo+np.arange(R))   # a values R..1
    return a, spf>a
def bands(n,D):
    a,ok=rough_mask(n)
    out=[]
    k=1
    while 2**k<=R:
        sel=(a>=2**k)&(a<2**(k+1))&(a>D)&ok
        out.append((1.0/a[sel]).sum()); k+=1
    return np.array(out)
random.seed(7)
prim={13:30030,17:510510,19:9699690,23:223092870,29:6469693230}
rnd=np.array([bands(random.randrange(N,2*N),0) for _ in range(60)])
print("k  random_mean  random_sd")
mu=rnd.mean(0); sd=rnd.std(0)
for D,Q in prim.items():
    rows=[]
    for _ in range(12):
        k=random.randrange(N//Q, 2*N//Q)
        rows.append(bands(k*Q,D))
    rows=np.array(rows); m=rows.mean(0)
    kD=int(math.log2(D))+1  # first band fully above D
    z=[(m[j]-mu[j])/(sd[j]/math.sqrt(12)) for j in range(kD,len(mu))]
    tot_p=m[kD:].sum(); tot_r=mu[kD:].sum()
    print(f"D={D}: mass past band 2^{kD+1}: primorial {tot_p:.3f} vs random {tot_r:.3f}; band z-scores", " ".join(f"{x:+.1f}" for x in z))
print("random per-band means", " ".join(f"{x:.3f}" for x in mu))
