import math,random,sys
def primes_upto(m):
    s=bytearray([1])*(m+1); s[0]=s[1]=0
    for i in range(2,int(m**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(m+1) if s[i]]
def lpf(x,P):
    for p in P:
        if p*p>x: return x
        if x%p==0: return p
    return x
P=primes_upto(200000)
random.seed(1)
for n in [10**8+random.randrange(10**6) for _ in range(3)]+[223092870*5, 223092870*5+1]:
    r=math.isqrt(n); tot=0; bands=[]
    k=1
    while 2**k<=r:
        s=0
        for a in range(2**k,min(2**(k+1),r+1)):
            if lpf(n-a,P)>a: s+=1/a
        bands.append(round(s,3)); tot+=s; k+=1
    print(n, round(tot,3), bands)
