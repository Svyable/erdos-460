#!/usr/bin/env python3
"""Lemma LEV numerical test driver (see PREDICTIONS_LEV.md). Runs ./rosser over families."""
import random, subprocess, statistics as st, math, sys
P31 = 200560490130  # 31#
primes31 = [2,3,5,7,11,13,17,19,23,29,31]
def crt(res):
    n, M = 0, 1
    for p, r in res:
        # solve x = n mod M, x = r mod p
        t = ((r - n) * pow(M, -1, p)) % p
        n, M = n + M * t, M * p
    return n % M
def greedy_residues(weights):
    # weights: dict offset a -> weight. Pick r_p to kill (a = r_p mod p) the max uncovered weight; increasing p.
    alive = dict(weights); res = []
    for p in primes31:
        best = max(range(p), key=lambda r: sum(w for a, w in alive.items() if a % p == r))
        res.append((p, best))
        alive = {a: w for a, w in alive.items() if a % p != best}
    return res, sum(alive.values())
random.seed(4600)
fam = {"random": [random.randrange(10**12, 2*10**12) for _ in range(30)],
       "primorial": [k*P31 for k in range(5, 10)]}
r1, left1 = greedy_residues({a: 1.0 for a in range(1000, 2000)})
rM, leftM = greedy_residues({a: 1.0/a for a in range(1000, 40000)})
base1, baseM = crt(r1), crt(rM)
fam["adv1000"] = [base1 + k*P31 for k in range(5, 10)]
fam["advMulti"] = [baseM + k*P31 for k in range(5, 10)]
print("greedy residues adv1000:", r1, "uncovered in [1000,2000):", left1, "(random expectation %.0f)" % (1000*math.prod(1-1/p for p in primes31)))
print("greedy residues advMulti:", rM)
scales = [1000, 1500, 2000, 3000, 5000, 7000, 10000, 20000]
allns = [(f, n) for f, ns in fam.items() for n in ns]
rows = []
with open("lev_raw.txt", "w") as out:
    out.write("family n A eta S sumtheta main R Rsmall Rlarge A/logA\n")
    for eta in (0.5, 0.25):
        for A in scales:
            inp = "\n".join(str(n) for f, n in allns) + "\n"
            p = subprocess.run(["./rosser", str(A), str(eta)], input=inp, capture_output=True, text=True)
            sys.stderr.write(p.stderr)
            for (f, n), line in zip(allns, p.stdout.strip().split("\n")):
                v = line.split(); out.write(f + " " + line + "\n")
                rows.append(dict(f=f, n=int(v[0]), A=int(v[1]), eta=float(v[2]), S=int(v[3]), th=float(v[4]),
                                 main=float(v[5]), R=float(v[6]), Rs=float(v[7]), Rl=float(v[8]), ref=float(v[9])))
            out.flush()
import json; json.dump(rows, open("lev_rows.json", "w"))
