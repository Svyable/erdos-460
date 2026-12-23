#!/usr/bin/env python3
import json, statistics as st, math
rows = json.load(open("lev_rows.json"))
def q(xs, p):
    xs = sorted(xs); k = (len(xs)-1)*p; i = int(k); f = k-i
    return xs[i] if i+1 >= len(xs) else xs[i]*(1-f)+xs[i+1]*f
out = open("lev_summary.txt", "w")
def P(*a): print(*a); print(*a, file=out)
viol = [r for r in rows if r["th"] > r["S"] + 1e-6]
P("Q1 sanity: runs with sum theta > S:", len(viol), "of", len(rows))
for eta in (0.5, 0.25):
    P("\n=== eta = %.2f (level D = A^%.2f, z = 2A, interval length A, n in [1e12, 2e12]) ===" % (eta, 2+eta))
    P("    A   main  A/logA | random(30): med|R| med|R|/sqrtA med|R|/(A/logA) frac(|R|<main/2) R[p10,p90]  S[p10,p90] med|Rsmall| med|Rlarge| | primorial med|R|/(A/logA) | adv1000 R (S) | advMulti R (S)")
    for A in sorted({r["A"] for r in rows}):
        sel = [r for r in rows if r["A"] == A and r["eta"] == eta]
        rnd = [r for r in sel if r["f"] == "random"]; pri = [r for r in sel if r["f"] == "primorial"]
        a1 = [r for r in sel if r["f"] == "adv1000"]; aM = [r for r in sel if r["f"] == "advMulti"]
        main = rnd[0]["main"]; ref = rnd[0]["ref"]
        aR = [abs(r["R"]) for r in rnd]
        frac = sum(1 for r in rnd if abs(r["R"]) < main/2)/len(rnd)
        P("%6d %6.1f %6.1f | %6.1f %5.2f %6.3f %4.2f [%6.1f,%6.1f] [%4.0f,%4.0f] %6.1f %6.1f | %6.3f | %s | %s" % (
            A, main, ref, st.median(aR), st.median(aR)/math.sqrt(A), st.median(aR)/ref, frac,
            q([r["R"] for r in rnd], .1), q([r["R"] for r in rnd], .9), q([r["S"] for r in rnd], .1), q([r["S"] for r in rnd], .9),
            st.median([abs(r["Rs"]) for r in rnd]), st.median([abs(r["Rl"]) for r in rnd]),
            st.median([abs(r["R"]) for r in pri])/ref,
            " ".join("%.0f(%d)" % (r["R"], r["S"]) for r in a1), " ".join("%.0f(%d)" % (r["R"], r["S"]) for r in aM)))
# worst cases: R < -main (lower bound vacuous) by family
P("\nRuns where the sieve lower bound main+R is <= 0 (vacuous at that scale):")
for eta in (0.5, 0.25):
    for f in ("random", "primorial", "adv1000", "advMulti"):
        sel = [r for r in rows if r["eta"] == eta and r["f"] == f]
        bad = [r for r in sel if r["main"] + r["R"] <= 0]
        P("  eta=%.2f %-10s %3d / %3d   at A in %s" % (eta, f, len(bad), len(sel), sorted({r["A"] for r in bad})))
# Q6
P("\nQ6: median|R| ratio eta0.25/eta0.5 and main ratio per A (random):")
for A in sorted({r["A"] for r in rows}):
    m5 = [abs(r["R"]) for r in rows if r["A"] == A and r["eta"] == .5 and r["f"] == "random"]
    m25 = [abs(r["R"]) for r in rows if r["A"] == A and r["eta"] == .25 and r["f"] == "random"]
    mn5 = [r["main"] for r in rows if r["A"] == A and r["eta"] == .5][0]; mn25 = [r["main"] for r in rows if r["A"] == A and r["eta"] == .25][0]
    P("  A=%6d |R| ratio %.2f  main %.1f vs %.1f" % (A, st.median(m25)/st.median(m5), mn25, mn5))
