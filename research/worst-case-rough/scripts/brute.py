import sys
def lpf(m):
    if m<2: return None
    d=2
    while d*d<=m:
        if m%d==0: return d
        d+=1
    return m
def isprime(m):
    return m>=2 and lpf(m)==m
for n in map(int,sys.argv[1:]):
    tot=0;pp=0;cp=0;bands={}
    for a in range(1,n):
        m=n-a; p=lpf(m)
        if m==1 or p>a:
            w=1/a; tot+=w
            j=a.bit_length()-1
            b=bands.setdefault(j,[0,0,0,0]); b[0]+=w; b[3]+=1
            if isprime(m): pp+=w; b[1]+=w
            else: cp+=w; b[2]+=w
    print('BRUTE',n,round(tot,9),round(pp,9),round(cp,9))
    for j in sorted(bands): print('  ',j,[round(x,9) for x in bands[j][:3]],bands[j][3])
