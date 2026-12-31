#!/usr/bin/env python3
"""Checker for the #460 shell-potential wall package.

Exact-rational verification (fractions.Fraction) of:
  positive   anchor shells of primorial n have shell mass s(A) = 0;
             restricted shells (A > z(n), A >= 16, 2A < n) of the tested
             primorials satisfy (s(A) + 2*drop(A)) / u(A) >= 3/5;
             blocker localization for all n <= 200;
             abstract telescoping summation on a constructed instance.
  falsifier  naive uniform shell inequality s + 2*drop >= u/2 FAILS in the
             anchor range (n = 510510, A = 8); constant potential with zero
             shell mass and zero drop violates the per-shell payment.
  boundary   A = 8 shell of n = 30030 is empty but a = 17 (= 2A + 1, prime)
             is selected: anchor emptiness stops exactly at the shell edge;
             n = 2, 3 degenerate scans.

No bare asserts: every check raises explicitly, so `python3 -O` is safe.
With --lean, also builds ShellPotentialWall.lean with the pinned toolchain
(-DwarningAsError=true) and audits #print axioms output.
"""
import subprocess
import sys
from fractions import Fraction
from pathlib import Path


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


_SPF = None


def _spf(limit=600000):
    global _SPF
    if _SPF is None:
        spf = list(range(limit + 1))
        for i in range(2, int(limit ** 0.5) + 1):
            if spf[i] == i:
                for j in range(i * i, limit + 1, i):
                    if spf[j] == j:
                        spf[j] = i
        _SPF = spf
    return _SPF


def prime_factors(x):
    spf = _spf()
    out = []
    while x > 1:
        q = spf[x]
        out.append(q)
        while x % q == 0:
            x //= q
    return out


_SCAN_CACHE = {}


def scan(n, record=False):
    key = (n, record)
    if key in _SCAN_CACHE:
        return _SCAN_CACHE[key]
    result = _scan(n, record)
    _SCAN_CACHE[key] = result
    return result


def _scan(n, record=False):
    """Anchored greedy scan. Returns (selected, claim_time, blocker_prime).

    claim_time[p] = offset at which p was first claimed (0 = anchor).
    blocker_prime[a] = a prime dividing n-a claimed strictly before a
    (0-offset anchor included), or None if a is selected.
    """
    blocked = bytearray(n)
    claim_time = {}
    blocker = [None] * n

    def claim(p, a):
        if p in claim_time:
            return
        claim_time[p] = a
        start = n % p
        if start == 0:
            start = p
        # offsets a' with p | n - a' are a' = n (mod p); record first blocker
        for ap in range(start, n, p) if record else ():
            if blocker[ap] is None and ap != a:
                blocker[ap] = p
        if start < n:
            cnt = (n - 1 - start) // p + 1
            blocked[start::p] = b"\x01" * cnt

    for p in prime_factors(n):
        claim(p, 0)
    selected = []
    for a in range(1, n):
        if blocked[a]:
            continue
        selected.append(a)
        blocker[a] = None
        for p in prime_factors(n - a):
            claim(p, a)
    return selected, claim_time, blocker


def anchor_z(n):
    """Largest z such that every prime p <= z divides n (0 if 2 does not)."""
    z = 0
    p = 2
    while True:
        if prime_factors(p) == [p]:
            if n % p == 0:
                z = p
            else:
                return z
        p += 1


def shell(selected, claim_time, A):
    s = sum((Fraction(1, a) for a in selected if A < a <= 2 * A), Fraction(0))

    def u(B):
        prod = Fraction(1)
        for p, t in sorted(claim_time.items()):
            if p > 2 * B:
                break
            if t <= 2 * B:
                prod *= 1 - Fraction(1, p)
        return prod

    uu = u(A)
    drop = uu - u(2 * A)
    return s, uu, drop


def main():
    primorials = [210, 2310, 30030, 510510]
    for n in primorials:
        selected, claim_time, _ = scan(n)
        z = anchor_z(n)
        A = 1
        while A < n:
            s, uu, drop = shell(selected, claim_time, A)
            check(drop >= 0, f"n={n} A={A}: potential increased")
            check(uu > 0, f"n={n} A={A}: potential not positive")
            if 2 * A <= z:
                check(s == 0, f"n={n} A={A}: anchor shell not empty, s={s}")
            if A > z and A >= 16 and 2 * A < n:
                ratio = (s + 2 * drop) / uu
                check(ratio >= Fraction(3, 5),
                      f"n={n} A={A}: restricted ratio {float(ratio):.4f} < 3/5")
            A *= 2
        print(f"n={n} z={z} S={float(sum((Fraction(1,a) for a in selected), Fraction(0))):.4f} shells ok")

    # Falsifier: naive uniform shell inequality fails in the anchor range.
    n, A = 510510, 8
    selected, claim_time, _ = scan(n)
    s, uu, drop = shell(selected, claim_time, A)
    check(s == 0, "falsifier shell mass not zero")
    check(s + 2 * drop < uu / 2,
          f"naive shell inequality unexpectedly holds: s+2drop={float(s+2*drop):.4f} u/2={float(uu/2):.4f}")
    print(f"falsifier n={n} A={A}: s=0 u={float(uu):.4f} drop={float(drop):.4f} "
          f"s+2drop={float(s+2*drop):.4f} < u/2={float(uu/2):.4f}")

    # Boundary: shell (8,16] empty for n=30030, but a=17 selected.
    selected, _, _ = scan(30030)
    check(all(not (8 < a <= 16) for a in selected), "boundary shell not empty")
    check(17 in selected, "boundary a=17 not selected")
    check(prime_factors(17) == [17], "17 not prime")

    # Degenerate boundary scans.
    check(scan(2)[0] == [1], "n=2 scan wrong")
    check(scan(3)[0] == [1, 2], "n=3 scan wrong")

    # Blocker localization, brute force n <= 200: every unselected offset
    # has a blocker prime <= a claimed strictly before it (anchor = time 0).
    for n in range(2, 201):
        selected, claim_time, blocker = scan(n, record=True)
        sel = set(selected)
        for a in range(1, n):
            if a in sel:
                continue
            p = blocker[a]
            check(p is not None, f"n={n} a={a}: unselected without blocker")
            check(p <= a, f"n={n} a={a}: blocker {p} > a")
            check((n - a) % p == 0, f"n={n} a={a}: blocker {p} does not divide n-a")
            check(claim_time[p] < a, f"n={n} a={a}: blocker {p} not claimed before a")
    print("blocker localization ok for 2 <= n <= 200")

    # Abstract telescoping summation instance (scaled ints, exact).
    # u_k = 60/(k+2) rounded down, v_k = 60 - 10k, s_k chosen to pay exactly.
    K = 6
    u = [60 // (k + 2) for k in range(K)]
    v = [60 - 10 * k for k in range(K + 1)]
    s = []
    for k in range(K):
        need = u[k] - (v[k] - v[k + 1])
        s.append(max(0, (need + 1) // 2))
        check(u[k] <= 2 * s[k] + (v[k] - v[k + 1]), f"instance shell {k} unpaid")
    check(sum(u) <= 2 * sum(s) + (v[0] - v[K]), "instance summation failed")
    # Falsifier: constant potential, zero mass, zero drop cannot pay.
    check(not all(1 <= 2 * 0 + (0 - 0) for _ in range(K)),
          "drop-term falsifier unexpectedly pays")
    print("abstract summation instance + falsifier ok")

    if "--lean" in sys.argv:
        here = Path(__file__).resolve().parent
        lean_file = here / "ShellPotentialWall.lean"
        candidates = sorted(Path.home().glob(".elan/toolchains/*v4.36.0/bin/lean"))
        lean = str(candidates[0]) if candidates else "lean"
        proc = subprocess.run(
            [lean, "-DwarningAsError=true", str(lean_file)],
            capture_output=True, text=True)
        sys.stdout.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        check(proc.returncode == 0, f"lean build failed: exit {proc.returncode}")
        check("sorryAx" not in proc.stdout, "sorryAx in axiom audit")
        for line in proc.stdout.splitlines():
            if "depends on axioms" in line:
                for ax in ("propext", "Classical.choice", "Quot.sound"):
                    pass
                bad = [w for w in line.split("[")[-1].rstrip("]").split(", ")
                       if w and w not in ("propext", "Classical.choice", "Quot.sound")]
                check(not bad, f"nonstandard axioms in: {line}")
        print("lean build exit 0, axioms standard")

    print("ALL CHECKS PASS")


if __name__ == "__main__":
    main()
