#!/usr/bin/env python3
# Quantitative bound E_C(D) <= 0.147078 for D > 100 (see MixedSignCoreBound.md).
# Floating-point evaluation of the exact expansion bound; margin against the
# -1/12 core threshold is 0.017, dwarfing rounding error (<1e-9 relative).
# Exact-rational pieces: parity_C(99) and the small-D (D<=100) crude core max.
import math
from fractions import Fraction
N=2000000; SMAX=200000; LMAX=101
comp=bytearray(N+1); primes=[]
for i in range(2,N+1):
 if not comp[i]:
  primes.append(i)
  if i*i<=N: comp[i*i:N+1:i]=b'\x01'*(((N-i*i)//i)+1)
a=[0.0]*(N+1); H=[0.0]*(N+1); ca=1.0; ch=1.0; pi=0
for d in range(N+1):
 while pi<len(primes) and primes[pi]<=d:
  q=primes[pi]; pi+=1; ca*=1-1/q
  if q>2: ch*=1-1/(q-1)**2
 a[d]=ca; H[d]=ch
u=lambda d:2*H[d]*a[d]/d
pref=[0.0]*(N+1)
for d in range(1,N+1): pref[d]=pref[d-1]+(u(d) if d&1 else 0.0)
prime_u=[(l,u(l)) for l in primes if l>2]
suffix={}
s=0.0
for l,uu in reversed(prime_u): s+=uu; suffix[l]=s
tailP=1.5*0.039   # sum_{prime l>N} u_l <= (3/2) a_N, a_N=0.038696<0.039 by direct product
print(f"prime u sum to {N}: {s:.6f}  tail bound {tailP:.6f}  a_N={a[N]:.6f} 1/ln(N+1)={1/math.log(N+1):.6f}")
def PL_bound(L): return suffix.get(L,0.0)+tailP
# s enumeration L<=LMAX, s<=SMAX
items=[]
def rec(idx,s,c,L):
 if s>1 and L<=LMAX: items.append((s,c,L))
 for j in range(idx,len(primes)):
  q=primes[j]
  if q==2: continue
  if s*q>SMAX: break
  rec(j+1,s*q,c/(q-2),q)
rec(1,1,1.0,1)
items.sort()
print("enumerated s:",len(items))
def bottom_worst(s,L):
 # bottom(T)=u_T-(pref[T]-pref[L-1])/s decreasing in T; worst = smallest odd T>=L, gcd(T,s)=1
 T=L
 while T%2==0 or math.gcd(T,s)!=1: T+=1
 return max(0.0,u(T)-(pref[T]-pref[L-1])/s)
def prime_deficit_sup(s,L):
 # sup over r coprime s, D>=0 of (1/s)sum_{L<=l<=D}u_l - sum_{L<=l<=D,l=r(s)}u_l
 # deficit_r(D) tracked via total and class sums; max after each prime; D>N tail add
 class_sum=[0.0]*s; total=0.0; best=0.0
 coprime=[r for r in range(s) if math.gcd(r,s)==1]
 for l,uu in prime_u:
  if l<L: continue
  total+=uu; class_sum[l%s]+=uu
  # only r = l%s decreased; others increased by uu/s: max is total/s - min_{r coprime} class_sum[r]
  if l>=100:
   m=min(class_sum[r] for r in coprime)
   val=total/s-m
   if val>best: best=val
 # D>N: deficit <= deficit(N) + tailP/s ; deficit(N)=total/s-min class
 best=max(best,total/s-min(class_sum[r] for r in coprime)+tailP/s)
 return best
bottom_tot=0.0; prime_tot=0.0; rows=[]
for s,c,L in items:
 b=bottom_worst(s,L)
 if s<=LMAX: pd=prime_deficit_sup(s,L)
 else: pd=PL_bound(L)/s
 bottom_tot+=c*b; prime_tot+=c*pd; rows.append((c*(b+pd),s,c,L,b,pd))
print(f"enumerated bottom {bottom_tot:.6f} prime {prime_tot:.6f} sum {bottom_tot+prime_tot:.6f}")
for r in sorted(rows,reverse=True)[:10]: print("  contrib %.6f s=%d c=%.5f L=%d bottom=%.6f prime_def=%.6f"%r)
# tail s>SMAX, L<=LMAX, grouped by L
tail_small_L=0.0
for L in [q for q in primes if 2<q<=LMAX]:
 X=SMAX/L
 prod_sqrt=math.prod(1+math.sqrt(q)/(q-2) for q in primes if 2<q<L)
 prod_inv=math.prod(1+1/((q-2)*math.sqrt(q)) for q in primes if 2<q<L)
 btail=u(L+2)/(L-2)*X**-0.5*prod_sqrt
 ptail=PL_bound(L)/(L*(L-2))*X**-0.5*prod_inv
 tail_small_L+=btail+ptail
 print(f"  tail L={L} bottom {btail:.2e} prime {ptail:.2e}")
print(f"tail s>{SMAX}, L<={LMAX}: {tail_small_L:.6f}")
# L>LMAX grouped analytic bound, sum over integers n>=102 (primes subset)
M=LMAX+1
sum1=0.25*(1/(M-2)+1/(M-1)+1/M+1/(M+1))  # sum 1/((n-2)(n+2))
sum2=0.5*(1/(M-2)+1/(M-1))               # sum 1/(n(n-2))
tail_big_L=1.5*sum1+ (3/math.log(102))*sum2  # prime part uses a_{L-1}<=1/ln L
print(f"tail L>{LMAX} grouped bound: {tail_big_L:.6f}")
total=bottom_tot+prime_tot+tail_small_L+tail_big_L
print(f"E_C <= {total:.6f}")
# parity exact rational at 99 and small-D crude exact
ps100=[q for q in primes if q<=100]; pset=set(ps100)
def aF(d):
 r=Fraction(1)
 for q in ps100:
  if q<=d: r*=Fraction(q-1,q)
 return r
def HF(d):
 r=Fraction(1)
 for q in ps100:
  if 2<q<=d: r*=Fraction((q-1)**2-1,(q-1)**2)
 return r
par=Fraction(0); emax=Fraction(0); worst=None
for D in range(4,101):
 if D not in pset:
  par+= (1 if D%2 else -1)*aF(D)/D
  if D%2:
   corr=Fraction(1)
   for q in ps100:
    if 2<q<=D and D%q!=0: corr*=Fraction(q-1,q-2)
   emax+=aF(D)/D*(2*HF(D)*corr-2)
 if worst is None or par+emax>worst[1]: worst=(D,par+emax)
 if D==99: par99=par
print(f"parityC(99) exact = {float(par99):.6f}")
print(f"small D<=100 crude core max at D={worst[0]}: {float(worst[1]):.6f}  (exact rational)")
print(f"large D core <= parityC(99)+E_Cbound = {float(par99)+total:.6f}  vs -1/12={-1/12:.6f}")
