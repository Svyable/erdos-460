"""Finite controls for simultaneous external blocking at one even endpoint."""

from collections import Counter
from math import gcd, isqrt, prod


def require(ok, *context):
    if not ok:
        raise RuntimeError(context)


def primes_below(bound):
    flags = bytearray([1]) * bound
    for p in range(2, isqrt(bound - 1) + 1):
        if flags[p]:
            for i in range(p * p, bound, p):
                flags[i] = 0
    return [p for p in range(2, bound) if flags[p]]


def exact_counts(a, expected):
    # Externality below the first shell is periodic in the odd primes < a.
    # Each surviving class can be lifted to an even endpoint congruent to
    # one modulo every target, since these extra moduli are coprime to it.
    primes = primes_below(a << len(expected))
    modulus = prod(p for p in primes if 2 < p < a)
    classes = list(range(modulus))
    counts = []
    for i in range(len(expected)):
        shell = [t for t in primes if a << i <= t < a << (i + 1)]
        require(shell, a, i)
        classes = [n for n in classes if all(gcd(n - t, modulus) > 1 for t in shell)]
        counts.append(len(classes))
    require(counts == expected, a, counts)
    print("A", a, "period", modulus, "class counts by depth", counts)


def witness(a, k):
    primes = primes_below(a << k)
    pool = [p for p in primes if 2 < p < a]
    targets = [t for t in primes if a <= t]
    pending = targets
    residues = {2: 0}
    for i, p in enumerate(pool):
        if len(pending) <= len(pool) - i:
            break
        # Break ties by earliest target. Assign the remaining primes singly.
        r = Counter(t % p for t in pending).most_common(1)[0][0]
        residues[p] = r
        old = len(pending)
        pending = [t for t in pending if t % p != r]
        require(len(pending) * p <= old * (p - 1), a, k, p)
    else:
        raise RuntimeError(("insufficient reserve", a, k))
    for q, t in zip(pool[i:], pending):
        residues[q] = t % q

    # Combine all target primes in one modulus, fixing residue 1 at each.
    residues[prod(targets)] = 1
    n, step = 0, 1
    for p, r in residues.items():
        n += step * (((r - n) * pow(step, -1, p)) % p)
        step *= p
    n += step
    require(n > a << k and n % 2 == 0, a, k)

    # Recover the actual least divisor, ignoring all assigned residues.
    # Scan in ascending order, including 2. Test each translate directly.
    table = [(p, n % p) for p in primes if p < a]
    counts = [0] * k
    for t in targets:
        require(n % t == 1, "lost target", t)
        q = next((p for p, r in table if t % p == r), None)
        require(q is not None and 2 < q < a and (n - t) % q == 0, "blocker", t, q)
        counts[(t // a).bit_length() - 1] += 1
    require(all(counts), "empty shell", a, counts)
    print("A", a, "depth", k, "sieve", i, "reserve used", len(pending),
          "shell counts", counts, "total", len(targets), "endpoint bits", n.bit_length())


if __name__ == "__main__":
    exact_counts(8, [24, 0])
    exact_counts(16, [937, 10, 0])
    for a, k in [(16, 2), (32, 3), (256, 4), (2048, 5)]:
        witness(a, k)
