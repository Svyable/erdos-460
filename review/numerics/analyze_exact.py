#!/usr/bin/env python3
"""Analysis of exact greedy data: 42N bound (incl. universal envelope U),
running means, 84-window consequence, zero lists, progression means."""
import sys, math
rows=[list(map(float,l.split())) for l in open(sys.argv[1])]
N=len(rows)
c=[0.0]*4; worst=[0]*4
out=[]
for i,r in enumerate(rows):
    n=i+1
    for j in range(4): c[j]+=r[j+1]
    if n in (10,100,1000,10000,20000,40000,60000) or n==N:
        out.append((n,[x/n for x in c]))
print("n  mean P_nozero  mean P_zero  mean U(envelope)  mean proper-first-greedy")
for n,m in out: print(n, " ".join(f"{x:.5f}" for x in m))
# max of running mean (ratio sum/N) over all N
best=[0]*4; c=[0.0]*4
for i,r in enumerate(rows):
    for j in range(4):
        c[j]+=r[j+1]; best[j]=max(best[j],c[j]/(i+1))
print("max over N of (1/N)sum_{n<=N}:", [round(x,5) for x in best], "(claim: <=42 for all families)")
# order check P<=U, G<=U
viol=sum(1 for r in rows if r[1]>r[3]+1e-12 or r[2]>r[3]+1e-12 or r[4]>r[3]+1e-12)
print("violations of P_b<=U or G<=U:",viol)
print("max P_nozero, argmax:", max((r[1],int(r[0])) for r in rows))
print("max P_zero, argmax:", max((r[2],int(r[0])) for r in rows))
print("max U:", max((r[3],int(r[0])) for r in rows))
for b,col in (("nozero",1),("zero",2)):
    z=[int(r[0]) for r in rows if r[col]==0]
    print(f"exact zeros ({b}):", z)
# window consequence: every m, exists n in (m,2m] with P<=84 -- report max over m of min over window
for col,name in ((1,"nozero"),(2,"zero"),(3,"U")):
    vals=[r[col] for r in rows]
    import collections
    # sliding min over (m,2m]
    worstm=0
    for m in range(1,N//2+1, max(1,N//2000)):
        worstm=max(worstm,min(vals[m:2*m]))
    print(f"max_m min_(m,2m] {name}: {worstm:.4f} (claim <=84)")
# tail fractions
for col,name in ((1,"nozero"),(2,"zero")):
    vals=sorted(r[col] for r in rows)
    qs=[0.5,0.9,0.99,0.999]
    print(name,"quantiles",[round(vals[int(q*N)-1],4) for q in qs])
    for T in (1,2,3,4):
        frac=sum(1 for v in vals if v>T)/N
        print(f"  frac P>{T}: {frac:.6f}  (Markov from 42N: <= {42/T:.2f})")
