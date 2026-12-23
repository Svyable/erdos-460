#!/usr/bin/env python3
"""Q4/Q5 exact checks and the small-scale (CRT-reachable) run of the LEV test."""
import json, subprocess, statistics as st, math
rows = json.load(open("lev_rows.json"))
ns = {}
for r in rows:
    ns.setdefault(r["f"], [])
    if r["n"] not in ns[r["f"]]: ns[r["f"]].append(r["n"])
def q(xs, p):
    xs = sorted(xs); k = (len(xs)-1)*p; i = int(k); f = k-i
    return xs[i] if i+1 >= len(xs) else xs[i]*(1-f)+xs[i+1]*f
out = open("lev_summary2.txt", "w")
def P(*a): print(*a); print(*a, file=out)
P("Q4 primorial/random median |R| ratio per A:")
for eta in (.5, .25):
    P(" eta", eta, ["%d:%.2f" % (A, st.median([abs(r["R"]) for r in rows if r["A"] == A and r["eta"] == eta and r["f"] == "primorial"]) /
                    st.median([abs(r["R"]) for r in rows if r["A"] == A and r["eta"] == eta and r["f"] == "random"])) for A in sorted({r["A"] for r in rows})])
P("Q5 adversarial R values outside the random [p5,p95] at A>=5000; and at A=1000 vs random p10:")
for eta in (.5, .25):
    for A in (1000, 5000, 7000, 10000, 20000):
        rnd = [r["R"] for r in rows if r["A"] == A and r["eta"] == eta and r["f"] == "random"]
        rS = [r["S"] for r in rows if r["A"] == A and r["eta"] == eta and r["f"] == "random"]
        lo, hi = q(rnd, .05), q(rnd, .95)
        adv = [r for r in rows if r["A"] == A and r["eta"] == eta and r["f"].startswith("adv")]
        if A == 1000:
            a1 = [r for r in adv if r["f"] == "adv1000"]
            P(" eta %.2f A=1000 random p10: R %.1f S %.1f | adv1000 below p10: R %d/5, S %d/5" % (eta, q(rnd, .1), q(rS, .1),
              sum(r["R"] < q(rnd, .1) for r in a1), sum(r["S"] < q(rS, .1) for r in a1)))
        else:
            P(" eta %.2f A=%d [%.1f,%.1f] outside: %s" % (eta, A, lo, hi, [(r["f"], round(r["R"], 1)) for r in adv if not lo <= r["R"] <= hi]))
allns = [(f, n) for f in ("random", "primorial", "adv1000", "advMulti") for n in ns[f]]
res = {}
SC = (4, 8, 12, 16, 24, 32, 64, 128, 256, 512)
with open("lev_small_raw.txt", "w") as o:
    for A in SC:
        p = subprocess.run(["./rosser", str(A), "0.5"], input="\n".join(str(n) for f, n in allns) + "\n", capture_output=True, text=True)
        for (f, n), line in zip(allns, p.stdout.strip().split("\n")):
            o.write(f + " " + line + "\n"); v = line.split()
            res.setdefault((A, f), []).append((int(v[3]), float(v[4]), float(v[5]), float(v[6])))
P("\nSmall scales, eta=0.5: median S, median R, and #runs where main+R<=0 (vacuous)")
for A in SC:
    line = "A=%4d main=%6.2f A/logA=%6.1f |" % (A, res[(A, "random")][0][2], A/math.log(A))
    for f in ("random", "primorial", "adv1000", "advMulti"):
        xs = res[(A, f)]
        line += " %s S=%.0f R=%.1f vac=%d/%d |" % (f[:4], st.median(x[0] for x in xs), st.median(x[3] for x in xs), sum(1 for x in xs if x[2]+x[3] <= 1e-9), len(xs))
    P(line)
