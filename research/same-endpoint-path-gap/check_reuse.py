"""Independent small-endpoint checks for GapReuse.lean. Run without -O."""
from itertools import product
from math import gcd, prod


def prime(p):
    return p >= 2 and all(p % i for i in range(2, p))


def verify(n, edges):
    gaps = {t-p for p, t in edges}
    cost = prod(n-g for g in gaps)
    owners = prod(p for p, _ in edges)
    assert cost % owners == 0
    wheel = prod(q**8 for q in [2, 3, 5] if owners % q)
    assert cost % (owners * gcd(cost, wheel)) == 0
    for cutoff in range((n+1)//2):
        short = [(p,t) for p,t in edges if (t-p)%2 == 0 and t-p <= 2*cutoff]
        budget = prod(n-2*i for i in range(1,cutoff+1))
        charge = prod(p for p,_ in short)
        assert budget % (charge * gcd(wheel, budget)) == 0


def run():
    total = repeats = 0
    for n in range(19):
        # Every target can be absent or assigned to one eligible prime.
        options = [[None] + [(p,t) for p in range(2,t) if prime(p) and (n-t)%p == 0]
                   for t in range(1,n+1)]
        for choices in product(*options):
            edges = [x for x in choices if x]
            verify(n, edges)
            total += 1
            repeats += len({p for p,_ in edges}) < len(edges)
    # At n=14 reuse is real, and both the second gap and its full charge matter.
    assert (14-5)%3 == (14-11)%3 == 0
    assert (14-2)*(14-8) == 3*3*8
    assert (14-2) % (3*3) != 0
    # Distinct targets cannot be dropped with duplicate edges.
    assert (5-2)%3 == 0 and (5-2)%9 != 0
    print(f"{total} assignments, {repeats} with repeated owners")


if __name__ == "__main__":
    run()
