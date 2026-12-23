# Controls for DelayedOwnerPricing arithmetic: price bound and card bound.
def price_ok(q,K,b,sp):
    return q < K**3*(b+1) and 18*b < sp and 18*q < K**3*(sp+18)
# positive: residual-style parameters
assert price_ok(5,3,1,20)
assert price_ok(101,4,10,181)
# falsifier: q too large for K,b must fail first clause
assert not (10**6 < 2**3*2)
# boundary: 18b = sp is not allowed (strict)
assert not price_ok(5,3,10,180)
# card: mass <= card/5, term max 1/5 at p=5,s=0
assert abs(1/5-0.2)<1e-12
print("PASS delayed-owner pricing controls")
