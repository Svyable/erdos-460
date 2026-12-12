from fractions import Fraction as Q
from math import gcd, lcm, prod
def require(x,msg):
    if not x: raise RuntimeError(msg)
def primes(D):
    return [p for p in range(2,D+1) if all(p%d for d in range(2,int(p**.5)+1))]
def run(Y,D):
    ps=primes(D)
    W=prod(p for p in ps if p<=Y)
    # Exact integer n=W**e, represented by modular exponentiation.
    e=lcm(*(p-1 for p in ps if p>Y))*(D*D+1)
    require(e>D*D and W>=2,'height')
    residue={q:pow(W,e,q) for q in ps}
    require(all(residue[q]==(0 if q<=Y else 1) for q in ps),'lock')
    chosen=[0]
    mods=[pow(W,e,g) for g in range(1,D+1)]
    def common(a,b):
        g=a-b
        return gcd((mods[g-1]-a)%g,g)
    for a in range(1,D+1):
        if all(common(a,b)==1 for b in chosen):chosen.append(a)
    predicted=[0,1]+[a for a in range(2,D+1) if gcd(a,W)==1 and all((a-1)%q for q in ps if q>Y)]
    require(chosen==predicted,'exact prefix')
    targets=0
    for p in ps:
        a=1+2*p
        if p<=Y or a>D or gcd(a,W)!=1:continue
        require(a not in chosen,'target selected')
        require([q for q in ps if (residue[q]-a)%q==0]==[p],'small factor')
        require([(b,common(a,b)) for b in chosen if b<a and common(a,b)>1]==[(1,p)],'unique blocker')
        require((p.bit_length()-1)*a<e,'near')
        targets+=1
    bound=1+prod(Q(q,q-1) for q in ps if q<=Y)
    w=sum((Q(1,a) for a in chosen if a),Q())
    require(w<=bound,'smooth sum')
    if Y==3:require(w<Q(11,6),'sharper 3-wheel')
    # Direct integer scan at manageable small endpoints.
    if e<100000:
        n=W**e
        actual=[0]
        for a in range(1,D+1):
            if all(gcd(n-a,n-b)==1 for b in actual):actual.append(a)
        require(actual==chosen,'direct')
    return len(chosen)-1,targets,w
def main():
    total=0
    for Y in [2,3,5,7,11,13,17]:
        for D in [max(Y+1,8),31,61,151,301]:
            if D<=Y:continue
            c,t,w=run(Y,D);total+=t
            print(Y,D,c,t,float(w))
    print('PASS',total,'unique near targets')
if __name__=='__main__':main()
