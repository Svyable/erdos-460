import math, subprocess, sys
def primes_upto(n):
 c=bytearray(n+1); r=[]
 for i in range(2,n+1):
  if not c[i]:
   r.append(i)
   if i*i<=n: c[i*i:n+1:i]=b'\x01'*(((n-i*i)//i)+1)
 return r,c
# residue classes mod 3*5*7*11=1155, prime near 2e6 in each coprime class
N=3000000; ps,comp=primes_upto(N)
classes={}
for p in ps:
 if p>=2000000:
  r=p%1155
  if r not in classes: classes[r]=p
  if len(classes)>=480: break
print('classes',len(classes),file=sys.stderr)
plist=sorted(classes.values())
import sys as _s
out=subprocess.check_output([_s.argv[1] if len(_s.argv)>1 else './core']+[str(p) for p in plist],text=True)
rows=[]
for line in out.splitlines():
 kv=dict(tok.split('=') for tok in line.split() if '=' in tok)
 rows.append((float(kv['E_C']),float(kv['core']),int(kv['p']),line))
rows.sort(reverse=True)
print('structured mod1155 near2e6: max E_C rows')
for r in rows[:5]: print(r[3])
print('max core',max(rows,key=lambda x:x[1])[3])
