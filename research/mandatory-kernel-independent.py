"""Independent small-cutoff witness-cover and arithmetic-deadline audit."""
from collections import defaultdict
from math import gcd,isqrt,prod
import csv
from pathlib import Path
def check(b,msg):
    if not b: raise AssertionError(msg)
def primes(D):
    s=bytearray(b'\1')*(D+1);s[:2]=b'\0\0'
    for p in range(2,isqrt(D)+1):
        if s[p]:s[p*p::p]=b'\0'*((D-p*p)//p+1)
    return [p for p in range(2,D+1) if s[p]]
def run(Y,row):
    n=prod(primes(Y));D=isqrt(n-1)
    hits=defaultdict(list)
    for p in primes(D//2):
        if p<=Y:continue
        r=n%p
        if not r%2:r+=p
        for d in range(r,D+1,2*p):
            if gcd(d,n)==1:hits[d].append(p)
    owner={};first={};deadline={};private=set();clauses=[];eligible=0;free=0
    direct=[n]
    for d in range(1,D+1,2):
        if gcd(d,n)!=1:continue
        ps=hits[d]
        possible=[p for p in ps if p in first]
        for p in ps:first.setdefault(p,d)
        # This pass uses only anchor-eligible offsets, not actual owner data.
        if not possible:
            for p in ps:deadline.setdefault(p,d)
        elif len(possible)==1:
            p=possible[0]
            if p in deadline and n%p!=1 and p<=Y*Y*first[p]:private.add(p)
            deadline.setdefault(p,d)
        used=[p for p in ps if p in owner]
        if Y<=19:
            ok=all(gcd(n-d,b)==1 for b in direct)
            check(ok==not_bool(used),"direct gcd mismatch")
            if ok:direct.append(n-d)
        if not used:
            owner.update((p,d) for p in ps)
        else:
            eligible+=1
            if any(owner[p]==1 or p>Y*Y*owner[p] for p in used):free+=1
            else:clauses.append(tuple(used))
    F={c[0] for c in clauses if len(c)==1}
    residual=[c for c in clauses if not F.intersection(c)]
    check(private<=F,"private deadline not mandatory")
    check(all(owner[p]<=d for p,d in deadline.items()),"deadline violated")
    actual=(eligible,free,len(clauses),len(F),len(residual))
    expected=tuple(int(row[k]) for k in ('rejected','free','clauses','mandatory','residual'))
    check(actual==expected,(Y,actual,expected))
    print(f"Y={Y} mandatory={len(F)} arithmetic_private={len(private)} deadlines={len(deadline)} residual={len(residual)}")
def not_bool(xs):return not xs
with (Path(__file__).parent/'mandatory-kernel.csv').open() as f:
    for row in csv.DictReader(f):
        Y=int(row['Y'])
        if Y<=31:run(Y,row)
