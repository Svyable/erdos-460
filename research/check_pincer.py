"""All endpoints of both reflected windows, including the extreme choices."""
def require(h):
    if not h:
        raise ValueError("reflected window escaped")

count = 0
for A in range(1, 14):
    B = 4*A
    n = 4*B
    for L in range(A+1):
        for i in range(B):
            t = n-2*B+i
            for j in range(A):
                u = 2*n-t+2*L+j
                h = u-L-n
                require(B <= h <= 3*B)
                for z in (-L,L):
                    require(t-4*A <= n-h-z <= t)
                    require(u-2*L <= n+h+z <= u)
                count += 1
# Omitting the 2L shift can move the left window beyond its donor.
A,L,j,t,n = 3,3,0,50,70
u = 2*n-t+j
h = u-L-n
require(n-h+L > t)
print(count, "pincers, unshifted reflection rejected")
