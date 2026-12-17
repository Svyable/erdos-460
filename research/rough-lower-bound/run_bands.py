#!/usr/bin/env python3
"""Drive bands.c over sample families and compare with pre-registered predictions P1-P4.
Outputs: bands_raw.csv (all rows), bands_summary.txt (tables)."""
import random, subprocess, math, sys
X = 10**6
def primes_upto(m):
    s = bytearray([1])*(m+1); s[0]=s[1]=0
    for i in range(2,int(m**0.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return s
S = primes_upto(2*X+2)
V = [1.0]*(2*X+3)
for t in range(1,2*X+3):
    V[t] = V[t-1]*((1-1/t) if S[t] else 1.0)
def Vf(t):
    t = int(math.floor(t)); return V[max(1,min(t,2*X+2))]
def run(n):
    out = subprocess.run(["./bands",str(n),str(X)],capture_output=True,text=True).stdout.split()
    return [list(map(float,l.split(","))) for l in out]
random.seed(460)
fams = {}
fams["random"] = [random.randrange(10**9,10**10) for _ in range(300)]
P23 = 223092870; P29 = P23*29
fams["kP23"] = [k*P23 for k in range(5,45)]
fams["kP23+1"] = [k*P23+1 for k in range(5,45)]
fams["kP23+12"] = [k*P23+12 for k in range(5,45)]
fams["P29,P29+1,P29+12"] = [P29, P29+1, P29+12]
rows = {}
with open("bands_raw.csv","w") as f:
    f.write("family,n,k,A,cnt,rough,c0,c1,c2,c3,T3,wsum\n")
    for fam,ns in fams.items():
        rows[fam] = []
        for n in ns:
            for r in run(n):
                rows[fam].append((n,r)); f.write(fam+","+",".join(str(int(x)) if i<10 else "%.10f"%x for i,x in enumerate(r))+"\n")
def band_preds(n, A, hi):
    L = math.log(n); sA = math.sqrt(A)
    b = [1, L, max(L,sA), max(L,sA,A)]
    surv = 0; cls=[0,0,0,0]
    for a in range(A, hi+1):
        surv += Vf(a)
        bb = [min(x,a) for x in b] + [a]
        for j in range(4): cls[j] += Vf(bb[j]) - Vf(bb[j+1])
    T3 = sum((2*A-p)/p for p in range(A+1,2*A) if p<=X and S[p] and p+0<2*A)
    return surv, cls, T3
out = open("bands_summary.txt","w")
def P(*a):
    print(*a); print(*a, file=out)
# P1-P3 on random family (predictions depend on n only via L; use median L)
P("== P1-P3: random n in [1e9,1e10], 300 samples, a<=1e6 ==")
P("k      A    obs_rough pred_rough ratio | class obs/pred: C0 C1 C2 C3 | T3 obs pred ratio | T3/rough")
nr = len(fams["random"]); Lmed = math.log(5.5e9)
byk = {}
for n,r in rows["random"]:
    byk.setdefault(int(r[1]),[]).append(r)
pooled_o=pooled_p=0
for k in sorted(byk):
    rs = byk[k]; A=int(rs[0][2]); hi=min(2*A-1,X)
    if A<4: continue
    m = lambda i: sum(x[i] for x in rs)/len(rs)
    surv,cls,T3p = band_preds(int(5.5e9),A,hi)
    if A>=64: pooled_o+=m(4); pooled_p+=surv
    cr = " ".join("%5.2f"%(m(5+j)/cls[j]) if cls[j]>=1 else "  -  " for j in range(4))
    P("%2d %8d %10.1f %10.1f %5.3f | %s | %8.1f %8.1f %5.3f | %5.3f"%(k,A,m(4),surv,m(4)/surv,cr,m(9),T3p,(m(9)/T3p if T3p else float('nan')),m(9)/m(4) if m(4) else float('nan')))
P("pooled A>=64 ratio %.4f"%(pooled_o/pooled_p))
# P4 primorial
def prim_model(y, A, hi):
    Py = [p for p in range(2,y+1) if S[p]]
    s=0
    for a in range(A,hi+1):
        if a<=y: s += (1 if a==1 else 0); continue
        if any(a%p==0 for p in Py): continue
        s += Vf(a)/Vf(y)
    return s
P("\n== P4: primorial families (mean over n) ==")
for fam in ["kP23","kP23+1","kP23+12","P29,P29+1,P29+12"]:
    byk={}
    for n,r in rows[fam]: byk.setdefault(int(r[1]),[]).append(r)
    P("-- "+fam+"  k A obs_rough model(kP) ratio  random-model  ratio")
    for k in sorted(byk):
        rs=byk[k]; A=int(rs[0][2]); hi=min(2*A-1,X); mo=sum(x[4] for x in rs)/len(rs)
        y = 23 if "23" in fam else 29
        pm = prim_model(y,A,hi); rm = sum(Vf(a) for a in range(A,hi+1))
        P("%2d %8d %10.2f %10.2f %6.3f %10.2f %6.3f"%(k,A,mo,pm,mo/pm if pm else float('nan'),rm,mo/rm))
# short sums
P("\n== short rough sums R_X (a<=1e6), excluding a=1 ==")
for fam,ns in fams.items():
    tot={}
    for n,r in rows[fam]: tot[n]=tot.get(n,0)+r[10]
    vals=sorted(v-1 for v in tot.values())
    P("%-18s count %3d  min %.4f  median %.4f  max %.4f"%(fam,len(vals),vals[0],vals[len(vals)//2],vals[-1]))
pred = sum(Vf(a)/a for a in range(2,X+1))
P("random-model mean sum_{2<=a<=1e6} V(a)/a = %.4f"%pred)
