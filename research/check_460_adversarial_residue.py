#!/usr/bin/env python3
"""Erdos 460(iii) attack 4: adversarial residue vs successive doubling bands.

Definitions (FC460Reference.lean, Svyable/erdos-460 main):
  selected a in [1,n): greedy by increasing a; a=1 always; else n-a coprime
  to n-b for all previously selected b.  I.e. offsets d=n-a pairwise coprime,
  claimed in decreasing d order.
  Proper(n,a): exists prime p<=a with p | n-a.  Rough: not Proper.
  roughSum/properSum: sum of 1/a over selected rough/proper a.
Truncation: selection of a<A depends only on a'<a, so band sums for a<A are
exact for any n>A.  Rough a<A needs spf(n-a)>a or n-a=1 (before selection).
Labels: a stall is a bounded-subsequence LEAD, not a disproof; growth on the
tested families rules out those constructions, not the worst case.
"""
import json, math, random
from fractions import Fraction

def primes_upto(N):
    sieve = bytearray(b"\x01") * (N + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(N ** .5) + 1):
        if sieve[i]:
            sieve[i*i::i] = b"\x00" * len(sieve[i*i::i])
    return [i for i in range(N + 1) if sieve[i]]

PRIMES = primes_upto(100000)

def factor_interval(n, Amax):
    """Distinct prime factors of d=n-a for a=1..Amax-1 (index a-1)."""
    lo = n - Amax + 1
    rem = list(range(lo, n))          # d values, ascending; a = n-d
    fac = [[] for _ in range(Amax - 1)]
    for p in PRIMES:
        if p * p >= n:
            break
        start = ((lo + p - 1) // p) * p
        for m in range(start, n, p):
            i = m - lo
            fac[i].append(p)
            while rem[i] % p == 0:
                rem[i] //= p
    for i in range(Amax - 1):
        if rem[i] > 1:
            fac[i].append(rem[i])     # prime remainder
    return fac  # index i <-> d=lo+i <-> a=n-lo-i=Amax-1-i

def band_profile(n, Amax):
    """Exact selected rough/proper band sums for a<Amax (Amax<=n)."""
    fac = factor_interval(n, Amax)
    blocked = set()
    bands = {}
    for a in range(1, Amax):
        d = n - a
        f = fac[Amax - 1 - a]
        if any(p in blocked for p in f):
            continue
        blocked.update(f)
        k = a.bit_length() - 1
        b = bands.setdefault(k, dict(rough=0.0, proper=0.0, rough_n=0,
                                     proper_n=0, rough_prime_d=0.0,
                                     rough_comp_d=0.0, rough_one=0.0))
        rough = (d == 1) or (f and f[0] > a)
        if rough:
            b["rough"] += 1.0 / a; b["rough_n"] += 1
            if d == 1: b["rough_one"] += 1.0 / a
            elif len(f) == 1 and f[0] == d: b["rough_prime_d"] += 1.0 / a
            else: b["rough_comp_d"] += 1.0 / a
        else:
            b["proper"] += 1.0 / a; b["proper_n"] += 1
    return bands

def naive_full(n):
    """Direct gcd greedy, full a<n. Cross-check oracle for small n."""
    sel_d, rough, proper = [], Fraction(0), Fraction(0)
    for a in range(1, n):
        d = n - a
        if a > 1 and any(math.gcd(d, e) > 1 for e in sel_d):
            continue
        sel_d.append(d)
        # proper iff some prime p<=a divides d iff gcd(d, prod primes<=a)>1
        # (d=1: gcd=1, rough). Use spf-style trial division instead:
        m, spf = d, None
        for p in PRIMES:
            if p * p > m: break
            if m % p == 0: spf = p; break
        if spf is None: spf = m
        if d == 1 or spf > a: rough += Fraction(1, a)
        else: proper += Fraction(1, a)
    return rough, proper

def rough_through(n, Amax):
    """Exact Fraction rough sum over selected a<Amax (small Amax)."""
    fac = factor_interval(n, Amax)
    blocked, tot = set(), Fraction(0)
    for a in range(1, Amax):
        d = n - a; f = fac[Amax - 1 - a]
        if any(p in blocked for p in f): continue
        blocked.update(f)
        if d == 1 or (f and f[0] > a): tot += Fraction(1, a)
    return tot

# ---------- controls ----------
def controls():
    out = {}
    # cross-check truncated sieve vs naive oracle, full range
    for n in [50, 97, 200, 499, 500]:
        r, p = naive_full(n)
        bands = band_profile(n, n)
        rs = sum(b["rough"] for b in bands.values())
        ps = sum(b["proper"] for b in bands.values())
        assert abs(rs - float(r)) < 1e-9 and abs(ps - float(p)) < 1e-9, n
    out["naive_crosscheck"] = "n in {50,97,200,499,500}: sieve==gcd-oracle exact"
    # primorial exact controls: n=kP rough through y (a<=y) == 1;
    # n=kP+1 rough through y+1 (a<=y+1) == 3/2.  [a<Amax form: Amax=y+1 / y+2]
    rows = []
    P = 1
    for y in [2, 3, 5, 7, 11, 13, 17, 19]:
        P *= y
        for k in [1, 2, 3, 5]:
            r1 = rough_through(k * P, y + 1)
            r2 = rough_through(k * P + 1, y + 2)
            rows.append(dict(y=y, P=P, k=k, kP=str(r1), kP1=str(r2),
                             ok=(r1 == 1 and r2 == Fraction(3, 2))))
    out["primorial_controls"] = rows
    out["primorial_all_ok"] = all(r["ok"] for r in rows)
    # boundary: a=1 always rough term 1; d=1 (a=n-1) rough if selected
    out["boundary_a1"] = str(rough_through(1000, 2))  # a=1 only -> 1
    # stated kill: n=12 mod 30030, every a in [14,28) proper-covered by p<=13
    kill = []
    for a in range(14, 28):
        cov = [p for p in [2,3,5,7,11,13] if p <= a and a % p == 12 % p]
        kill.append(dict(a=a, covering_primes=cov))
    out["kill_12mod30030_[14,28)"] = kill
    out["kill_all_covered"] = all(k["covering_primes"] for k in kill)
    return out

# ---------- covering optimisation over residues c_p = n mod p ----------
def optimise_cover(plist, Amax=65536, Amin=14, seeds=40):
    """Minimise uncovered weight sum_{Amin<=a<Amax, forall p<=min(a,maxP):
    a!=c_p mod p} 1/a over choices c_p. Coordinate descent, multi-start.
    Uncovered weight is an UPPER bound on selected rough weight in range
    (selection and primes in (maxP,a] only remove terms)."""
    import numpy as np
    a = np.arange(Amin, Amax)
    w = 1.0 / a
    def evaluate(c):
        cov = np.zeros(len(a), dtype=bool)
        for p in plist:
            cov |= (a >= p) & (a % p == c[p] % p)
        return float(w[~cov].sum()), cov
    starts = [{p: 0 for p in plist}, {p: 12 % p for p in plist},
              {p: 1 % p for p in plist}]
    rng = random.Random(460)
    for _ in range(seeds):
        starts.append({p: rng.randrange(p) for p in plist})
    best = None
    for c0 in starts:
        c = dict(c0)
        for _ in range(30):
            changed = False
            # cover count excluding each p in turn
            cnt = np.zeros(len(a), dtype=int)
            masks = {}
            for p in plist:
                masks[p] = (a >= p) & (a % p == c[p] % p)
                cnt += masks[p]
            for p in plist:
                others = cnt - masks[p]
                free = others == 0
                # gain of residue r: weight of free a>=p with a% p==r
                gains = np.zeros(p)
                sel = free & (a >= p)
                np.add.at(gains, a[sel] % p, w[sel])
                r = int(gains.argmax())
                if r != c[p] % p:
                    c[p] = r; changed = True
                    masks[p] = (a >= p) & (a % p == r)
                    cnt = others + masks[p]
            if not changed:
                break
        val, _ = evaluate(c)
        if best is None or val < best[0]:
            best = (val, dict(c))
    val, c = best
    _, cov = evaluate(c)
    bands = {}
    for k in range(Amin.bit_length() - 1, Amax.bit_length()):
        m = (a >= 2**k) & (a < 2**(k+1))
        if m.any():
            bands[k] = dict(uncovered=float(w[m & ~cov].sum()),
                            total=float(w[m].sum()))
    return dict(plist=plist, c={str(p): c[p] for p in plist},
                uncovered_total=val, bands={str(k): v for k, v in bands.items()},
                primorial_uncovered=evaluate({p: 0 for p in plist})[0],
                twelve_uncovered=evaluate({p: 12 % p for p in plist})[0])

def crt(cdict):
    """Solve n = c_p (mod p); return (r, M)."""
    r, M = 0, 1
    for p, c in cdict.items():
        p = int(p)
        t = ((c - r) * pow(M, -1, p)) % p
        r += M * t; M *= p
    return r, M

def summarise(name, n, Amax):
    bands = band_profile(n, Amax)
    ks = sorted(bands)
    return dict(name=name, n=n, Amax=Amax,
                bands={str(k): bands[k] for k in ks},
                rough_cum=sum(bands[k]["rough"] for k in ks),
                proper_cum=sum(bands[k]["proper"] for k in ks))

def main():
    res = {"controls": controls()}
    print("controls ok:", res["controls"]["primorial_all_ok"],
          res["controls"]["kill_all_covered"], flush=True)
    for plist in [[2,3,5,7,11,13], [2,3,5,7,11,13,17,19]]:
        key = f"cover_p<={plist[-1]}"
        res[key] = optimise_cover(plist)
        print(key, res[key]["c"], "uncovered", round(res[key]["uncovered_total"],4),
              "primorial", round(res[key]["primorial_uncovered"],4), flush=True)
    # instantiate residues at comparable magnitude, exact greedy a<65536
    Amax = 65536
    cases = []
    r13, M13 = crt(res["cover_p<=13"]["c"])
    r19, M19 = crt(res["cover_p<=19"]["c"])
    res["residues"] = dict(adv13=[r13, M13], adv19=[r19, M19])
    for t in [300, 301, 302]:
        cases.append(summarise(f"adv13 t={t}", r13 + M13 * t, Amax))
    for t in [1, 2]:
        cases.append(summarise(f"adv19 t={t}", r19 + M19 * t, Amax))
    P19 = 9699690
    cases.append(summarise("primorial 19#", P19, Amax))
    cases.append(summarise("primorial 19#+1", P19 + 1, Amax))
    cases.append(summarise("primorial 2*19#", 2 * P19, Amax))
    cases.append(summarise("12mod30030", 12 + 30030 * 300, Amax))
    rng = random.Random(12345)
    for i in range(6):
        cases.append(summarise(f"random{i}", rng.randrange(8_000_000, 12_000_000), Amax))
    res["cases_a<65536"] = cases
    for c in cases:
        print(c["name"], c["n"], "rough", round(c["rough_cum"],4),
              "proper", round(c["proper_cum"],4), flush=True)
    # full-scale band profile, n~1e6, all a<n: successive bands to the top
    full = []
    n_adv = r13 + M13 * 33
    full.append(summarise("adv13 full", n_adv, n_adv))
    n_pri = 30030 * 33
    full.append(summarise("primorial 13#*33 full", n_pri, n_pri))
    full.append(summarise("primorial 13#*33+1 full", n_pri + 1, n_pri + 1))
    rng2 = random.Random(999)
    n_rnd = rng2.randrange(900_000, 1_100_000)
    full.append(summarise("random full", n_rnd, n_rnd))
    res["full_n~1e6"] = full
    for c in full:
        print(c["name"], c["n"], "rough", round(c["rough_cum"],4),
              "proper", round(c["proper_cum"],4), flush=True)
    with open("adversarial_results.json", "w") as fh:
        json.dump(res, fh, indent=1)
    print("wrote adversarial_results.json")

if __name__ == "__main__":
    main()
