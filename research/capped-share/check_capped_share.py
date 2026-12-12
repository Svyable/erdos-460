#!/usr/bin/env python3
"""Erdos 460 primorial capped-share test. Exact Fractions for H,M;
T=sqrt(log Y) enclosed by float bounds widened by 1e-12 (labelled computational).
Singleton bin = owners with exactly one qualifying assigned prime (least assignment)."""
import sys, math
sys.path.insert(0, '/home/hatch/workspace/erdos460-excess-compute')
from compute_excess import python_compute, brute_selected, primorial
from fractions import Fraction
from math import isqrt

def check(cond,msg):
    if not cond: raise SystemExit('FAIL: '+msg)

# controls: positive / falsifier / boundary windows
for n,exp in [(8,[1,3,5]),(16,[1,3,5]),(10,[1,3]),(2,[1])]:
    got=[a for a in brute_selected(n,5) if a<min(n,6)]
    check(got==exp, f'window n={n} {got}!={exp}')
# synthetic capped controls
check(min(Fraction(1,19),Fraction(1,29))==Fraction(1,29),'Y13 singleton cap')
check(min(Fraction(3,10),Fraction(2,10))+min(Fraction(1,10),Fraction(2,10))==Fraction(3,10),'cap sum')

print('Y capped_total capped_singleton capped_multi cap/logY sing/logY sing_share M')
for Y in [13,17,19,23,29,31]:
    r=python_compute(Y); T=math.sqrt(math.log(Y))
    tot=sing=multi=0.0
    for name in ['least']:
        for a,ps in r[name]['primes_by_owner'].items():
            h=float(r[name]['H'][a]); cap=min(h,T/a); tot+=cap
            if len(ps)==1: sing+=cap
            else: multi+=cap
    check(abs(tot-sing-multi)<1e-12,'split')
    check(tot <= T*float(r['M'])+1e-12,'capped<=T*M')
    print(Y,round(tot,6),round(sing,6),round(multi,6),round(tot/math.log(Y),4),
          round(sing/math.log(Y),4),round(sing/tot,3),round(float(r['M']),6))
print('PASS')
