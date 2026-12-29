#!/usr/bin/env python3
"""Part B of the LEV test: huge n (30/60/100 digits). See PREDICTIONS_LEV.md."""
import random, subprocess, json, math, statistics as st
def primes_upto(m):
    return [p for p in range(2, m+1) if all(p % q for q in range(2, int(p**0.5)+1))]
PR = primes_upto(2000)
def crt(res):
    n, M = 0, 1
    for p, r in res:
        t = ((r - n) * pow(M, -1, p)) % p
        n, M = n + M*t, M*p
    return n % M, M
def greedy(weights, primes):
    alive = dict(weights); res = []
    for p in primes:
        tot = [0.0]*p
        for a, w in alive.items(): tot[a % p] += w
        b = max(range(p), key=lambda r: tot[r]); res.append((p, b))
        alive = {a: w for a, w in alive.items() if a % p != b}
    return res, alive
random.seed(46000)
fam = []; info = {}
for dg in (30, 60, 100):
    ys = [p for p in PR if math.prod(q for q in PR if q <= p) <= 10**dg]; y = ys[-1]
    Py = math.prod(q for q in PR if q <= y); ps = [q for q in PR if q <= y]
    for _ in range(10): fam.append((dg, "random", random.randrange(10**(dg-1), 10**dg)))
    for k in (1, 2, 3): fam.append((dg, "primorial", k*Py))
    rb, aliveB = greedy({a: 1.0 for a in range(1000, 2000)}, ps)
    rm, aliveM = greedy({a: 1.0/a for a in range(1000, 40000)}, ps)
    nb, _ = crt(rb); nm, _ = crt(rm)
    for k in (1, 2, 3): fam.append((dg, "advBand", nb + k*Py)); fam.append((dg, "advMulti", nm + k*Py))
    info[dg] = dict(y=y, primes=len(ps), advBand_uncovered=len(aliveB), random_expect=round(1000*math.prod(1-1/q for q in ps), 1))
    print(dg, info[dg], flush=True)
rows = []
for A in (1000, 2000, 5000, 10000, 20000):
    p = subprocess.run(["./rosser_big", str(A), "0.5"], input="\n".join(str(n) for _, _, n in fam) + "\n", capture_output=True, text=True)
    for (dg, f, n), line in zip(fam, p.stdout.strip().split("\n")):
        v = line.split(); rows.append(dict(dg=dg, f=f, A=A, S=int(v[3]), th=float(v[4]), main=float(v[5]), R=float(v[6]), Rs=float(v[7]), Rl=float(v[8]), ref=float(v[9])))
    print("done A", A, flush=True)
json.dump(dict(rows=rows, info=info, ns=[(dg, f, str(n)) for dg, f, n in fam]), open("lev_big.json", "w"))
out = open("lev_big_summary.txt", "w")
def P(*a): print(*a); print(*a, file=out)
P("info:", info)
P("Q1 sanity sum theta <= S violations:", sum(r["th"] > r["S"] + 1e-6 for r in rows))
for dg in (30, 60, 100):
    P("\n== %d digits (y = %d) ==  A main | random: medS [minR,maxR] med|R|/sqrtA vac | primorial S (R) | advBand S (R) | advMulti S (R)" % (dg, info[dg]["y"]))
    for A in (1000, 2000, 5000, 10000, 20000):
        s = [r for r in rows if r["dg"] == dg and r["A"] == A]
        rnd = [r for r in s if r["f"] == "random"]
        fmt = lambda f: " ".join("%d(%.0f)" % (r["S"], r["R"]) for r in s if r["f"] == f)
        P("%6d %6.1f | %5.0f [%6.1f,%6.1f] %5.2f %d | %s | %s | %s" % (A, rnd[0]["main"], st.median(r["S"] for r in rnd), min(r["R"] for r in rnd), max(r["R"] for r in rnd),
          st.median(abs(r["R"]) for r in rnd)/math.sqrt(A), sum(r["main"]+r["R"] <= 0 for r in rnd), fmt("primorial"), fmt("advBand"), fmt("advMulti")))
