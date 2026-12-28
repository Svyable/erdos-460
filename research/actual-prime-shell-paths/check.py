from collections import Counter
X=20000
spf=list(range(X+1))
for p in range(2,int(X**.5)+1):
    if spf[p]==p:
        for q in range(p*p,X+1,p):
            if spf[q]==q:spf[q]=p
checks=edges=strict=0
for A in (4,8,16,32,64,128,256):
    ps=[i for i in range(A,2*A) if spf[i]==i]
    for n in range(2*A,X+1):
        P={p for p in ps if n%p}
        T={p:spf[n-p] for p in P if A<=spf[n-p]<p}
        if not set(T.values())<=P or len(T)!=len(set(T.values())):raise RuntimeError("map")
        r=len(P)-len(T); E=len(T); G=sorted(p-q for p,q in T.items())
        total=sum(G)
        if total>r*(A-1):raise RuntimeError("boundary")
        cnt=Counter(G)
        B=0;power=1
        while power*A<=n: power*=A; B+=1
        for p,q in T.items():
            if (p-q)%2 or (n-(p-q))%q:raise RuntimeError("gap")
        for delta,count in cnt.items():
            if A**count>n-delta:raise RuntimeError("product")
        floor_cost=2*sum((i+B-1)//B for i in range(1,E+1))
        if total<floor_cost or B*floor_cost<E*E+B*E:raise RuntimeError("budget")
        checks+=1;edges+=E
        if total>floor_cost:strict+=1
print("shell checks",checks,"edges",edges,"strict",strict)
