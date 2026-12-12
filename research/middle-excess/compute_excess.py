#!/usr/bin/env python3
"""Erdos 460 primorial anchored-greedy middle-owner excess computation.

Definitions (pinned; see README.md for discussion):
  n = P(Y) = prod_{p<=Y} p,  D = floor(sqrt(n-1)), offsets a = 1..D.
  a is rough iff gcd(a,n)=1 (equivalently gcd(n-a,n)=1).
  Anchored greedy: scan a increasing; rough a is selected iff its mark
  n-a is coprime to every earlier selected mark.  Equivalently, no
  prime ell in (Y,D) with ell | n-a is active, where ell is active
  once an earlier selected owner c with ell | n-c exists (owner unique).
  Middle owners: selected a > Y.  (The only selected a <= Y is a=1.)
  M(Y) = sum_{selected Y<a<=D} 1/a.

  Two assignments of distinct primes to middle owners:
   * least:  each rejected rough middle offset d (Y<d<=D) is assigned
     its least blocking prime p (active, p | n-d); p goes to owner(p).
     H_a = sum of 1/p over distinct such p with owner a and p <= a*Y^2.
   * active: every active prime p that blocks >=1 rejected rough
     middle offset goes to owner(p); same qualifying cut p <= a*Y^2.
     This is an upper envelope: any one-witness-per-d assignment's
     distinct prime set is a subset of the active set, owner by owner.
  Qualifying use: the marking use d satisfies a<d<=D and also
  d <= p**((log2 log2 p)**4); the latter is checked numerically for
  every first use (max log-ratio reported, always << 1 here).
  Excess: E_T = sum_{middle owners a} max(H_a - T/a, 0),
  T in {sqrt(log Y), 1, 2, 4} (log = natural log).

Rigour: the C++ core (excess_core.cpp) accumulates scaled integer sums
sum floor(2^62/x); every reported mass/excess is an interval
[low, high] derived from those integers (width ~1e-12 or less).
T = sqrt(log Y) is bounded with 50-digit Decimal arithmetic.
Distribution statistics (quantiles, bucket excesses, delays) are
long-double floats; top-owner a*H_a values are re-verified exactly
with Fractions in this driver.

Controls (all explicit raises, no assert, so `python3 -O` is safe):
  brute-force gcd greedy vs factor-list method (small primorials),
  C++ core vs independent Python implementation (Y<=31),
  positive/falsifier/boundary synthetic controls, internal
  consistency and exact top-owner divisibility checks at every Y.

Usage: python3 compute_excess.py [--ys 13,17,...] [--skip-controls]
Writes results.json, summary.csv, top_owners.csv next to this script.
"""
import argparse
import csv
import json
import math
import os
import shutil
import subprocess
import sys
from decimal import Decimal, getcontext
from fractions import Fraction
from math import gcd, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
SCALE = 1 << 62


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


# ---------------------------------------------------------------- primes
def primes_upto(N):
    if N < 2:
        return []
    sieve = bytearray(b"\x01") * (N + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, isqrt(N) + 1):
        if sieve[i]:
            step = i
            start = i * i
            sieve[start:N + 1:step] = b"\x00" * ((N - start) // step + 1)
    return [i for i, v in enumerate(sieve) if v]


def primorial(Y):
    n = 1
    for p in primes_upto(Y):
        n *= p
    return n


def qualifying(p, a, Y):
    """Middle-owner qualifying cut: owner strictly middle, p <= a*Y^2."""
    return a > Y and p <= a * Y * Y


def excess_term(H, T, a):
    """Exact excess contribution for Fraction H, T."""
    v = H - Fraction(T, a)
    return v if v > 0 else Fraction(0)


# ------------------------------------------------- independent Python model
def python_compute(Y):
    """Factor-list greedy in pure Python; exact Fractions. Small Y only."""
    n = primorial(Y)
    D = isqrt(n - 1)
    rough = bytearray(b"\x01") * (D + 1)
    rough[0] = 0
    for p in primes_upto(Y):
        rough[p:D + 1:p] = b"\x00" * ((D - p) // p + 1)
    factors = {}
    for p in primes_upto(D - 1):
        if p <= Y:
            continue
        r = n % p
        for a in range(r, D + 1, p):
            if rough[a]:
                factors.setdefault(a, []).append(p)
    owner = {}
    selected = []
    least_used = set()
    active_used = set()
    rejected_middle = 0
    for a in range(1, D + 1):
        if not rough[a]:
            continue
        fac = factors.get(a, [])
        active = [p for p in fac if p in owner]
        if not active:
            selected.append(a)
            for p in fac:
                check(p not in owner, f"Y={Y} owner collision p={p}")
                owner[p] = a
        elif a > Y:
            rejected_middle += 1
            least_used.add(min(active))
            active_used.update(active)
    result = {
        "n": n, "D": D, "selected": selected,
        "selected_middle": [a for a in selected if a > Y],
        "rejected_middle": rejected_middle,
        "M": sum((Fraction(1, a) for a in selected if a > Y), Fraction(0)),
        "owner": owner,
    }
    for name, used in (("least", least_used), ("active", active_used)):
        H = {}
        primes_by_owner = {}
        for p in used:
            a = owner[p]
            if qualifying(p, a, Y):
                primes_by_owner.setdefault(a, set()).add(p)
        for a, ps in primes_by_owner.items():
            H[a] = sum((Fraction(1, p) for p in ps), Fraction(0))
        result[name] = {
            "H": H,
            "primes_by_owner": primes_by_owner,
            "qual_mass": sum(H.values(), Fraction(0)),
            "excess": {T: sum((excess_term(h, T, a) for a, h in H.items()),
                               Fraction(0)) for T in (1, 2, 4)},
            "max_ah": max((a * h for a, h in H.items()), default=Fraction(0)),
        }
    return result


def brute_selected(n, D):
    """Direct anchored greedy by gcd of marks, offsets 1..D."""
    sel, marks = [], []
    for a in range(1, D + 1):
        m = n - a
        if gcd(m, n) != 1:
            continue
        if all(gcd(m, x) == 1 for x in marks):
            sel.append(a)
            marks.append(m)
    return sel


# ------------------------------------------------------------------- C core
def build_core():
    build_dir = os.path.join(HERE, "build")
    os.makedirs(build_dir, exist_ok=True)
    exe = os.path.join(build_dir, "excess_core")
    src = os.path.join(HERE, "excess_core.cpp")
    cxx = os.environ.get("CXX") or shutil.which("g++") or shutil.which("c++") \
        or shutil.which("clang++")
    check(cxx is not None, "no C++ compiler found (set CXX)")
    env = dict(os.environ)
    env["TMPDIR"] = build_dir  # compiler scratch stays in workspace
    subprocess.run([cxx, "-O2", "-std=c++17", "-o", exe, src],
                   check=True, env=env)
    return exe


def t_sqrt_log_bounds(Y):
    getcontext().prec = 50
    t = Decimal(Y).ln().sqrt()
    eps = Decimal("1e-30")
    return t - eps, t + eps, float(t)


def run_core(exe, Y):
    lo, hi, t_float = t_sqrt_log_bounds(Y)
    out = subprocess.run([exe, str(Y), str(lo), str(hi)],
                         check=True, capture_output=True, text=True)
    data = json.loads(out.stdout)
    data["t_sqrt_log_Y"] = t_float
    return data


def scaled_interval(low_scaled_str, count):
    """Interval for sum of `count` terms 1/x from sum floor(SCALE/x)."""
    low = int(low_scaled_str)
    return low / SCALE, (low + count) / SCALE


# ------------------------------------------------------------------ controls
def controls(exe):
    # Positive / falsifier / boundary window controls (direct gcd greedy).
    check([a for a in brute_selected(8, 5)] == [1, 3, 5], "n=8 window")
    check([a for a in brute_selected(16, 5)] == [1, 3, 5], "n=16 window")
    check([a for a in brute_selected(10, 5)] == [1, 3], "n=10 falsifier")
    check(brute_selected(2, 1) == [1], "n=2 boundary")

    # Synthetic boundary/falsifier controls for the qualifying cut.
    check(qualifying(1250, 50, 5), "p = a*Y^2 boundary must qualify")
    check(not qualifying(1251, 50, 5), "p = a*Y^2+1 must not qualify")
    check(not qualifying(47, 5, 5), "owner a=Y is not middle")
    check(qualifying(47, 6, 5), "owner a=Y+1, small p qualifies")
    check(excess_term(Fraction(1, 10), 1, 10) == 0, "aH=T excess is 0")
    check(excess_term(Fraction(1, 11), 1, 10) == 0, "aH<T excess is 0")
    check(excess_term(Fraction(1, 9), 1, 10) == Fraction(1, 90),
          "aH>T excess positive")
    # Distinct-prime falsifier: counting a prime twice would double mass.
    check(sum(Fraction(1, p) for p in {47, 47}) == Fraction(1, 47),
          "distinct prime counted once")

    # Brute gcd greedy vs factor-list method, exact agreement.
    for Y in (5, 7, 11, 13):
        pc = python_compute(Y)
        brute = brute_selected(pc["n"], pc["D"])
        check(brute == pc["selected"],
              f"Y={Y} brute selected != factor-list selected")
        check(all(gcd(pc["n"] - a, pc["n"]) == 1 for a in brute),
              f"Y={Y} selected mark not coprime to n")

    # C++ core vs independent Python, exact enclosures must contain truth.
    for Y in (13, 19, 29, 31):
        pc = python_compute(Y)
        cc = run_core(exe, Y)
        check(cc["D"] == pc["D"] and int(cc["n"]) == pc["n"], f"Y={Y} n/D")
        check(cc["selected_middle"] == len(pc["selected_middle"]),
              f"Y={Y} selected_middle count")
        check(cc["rejected_middle"] == pc["rejected_middle"],
              f"Y={Y} rejected_middle count")
        lo, hi = scaled_interval(cc["m_scaled_low"], cc["selected_middle"])
        check(lo <= float(pc["M"]) <= hi,
              f"Y={Y} M enclosure [{lo},{hi}] misses exact {float(pc['M'])}")
        for name in ("least", "active"):
            ca = cc["assignments"][name]
            pa = pc[name]
            check(ca["owners_with_h"] == len(pa["H"]),
                  f"Y={Y} {name} owners_with_h")
            qlo, qhi = scaled_interval(
                ca["used_by_category"]["middle"]["qual_mass_scaled_low"],
                ca["used_by_category"]["middle"]["qual_count"])
            check(qlo - 1e-15 <= float(pa["qual_mass"]) <= qhi + 1e-15,
                  f"Y={Y} {name} qual mass enclosure misses exact")
            check(abs(ca["ah_max"] - float(pa["max_ah"])) < 1e-9,
                  f"Y={Y} {name} max aH mismatch")
            for T in (1, 2, 4):
                e = ca["excess"][str(T)]
                elo = int(e["excess_low_scaled"]) / SCALE
                ehi = int(e["excess_high_scaled"]) / SCALE
                exact = float(pa["excess"][T])
                check(elo - 1e-15 <= exact <= ehi + 1e-15,
                      f"Y={Y} {name} T={T} excess enclosure "
                      f"[{elo},{ehi}] misses exact {exact}")
                check(e["ambiguous"] == 0,
                      f"Y={Y} {name} T={T} ambiguous contributors")
    print("controls: PASS (brute Y=5,7,11,13; C vs Python Y=13,19,29,31; "
          "boundary/falsifier synthetics)")


def validate_result(cc):
    """Internal consistency + exact top-owner checks at every Y."""
    Y = cc["Y"]
    n = int(cc["n"])
    check(n == primorial(Y), f"Y={Y} n is not primorial")
    check(cc["D"] == isqrt(n - 1), f"Y={Y} D != floor(sqrt(n-1))")
    check(cc["rough_middle"] == cc["selected_middle"] + cc["rejected_middle"],
          f"Y={Y} rough middle split")
    m_lo, m_hi = scaled_interval(cc["m_scaled_low"], cc["selected_middle"])
    check(m_hi - m_lo < 1e-9, f"Y={Y} M enclosure too wide")
    for name in ("least", "active"):
        ca = cc["assignments"][name]
        check(ca["max_first_use_log_ratio"] < 1.0,
              f"Y={Y} {name} qualifying-use upper bound violated")
        check(sum(b["owners"] for b in ca["k_distribution"])
              == ca["owners_with_h"], f"Y={Y} {name} k distribution sum")
        for tname, e in ca["excess"].items():
            elo = int(e["excess_low_scaled"]) / SCALE
            ehi = int(e["excess_high_scaled"]) / SCALE
            check(elo - 1e-12 <= e["excess_ld"] <= ehi + 1e-12,
                  f"Y={Y} {name} T={tname} excess_ld outside enclosure")
            check(ehi - elo < 1e-9,
                  f"Y={Y} {name} T={tname} excess enclosure too wide")
            kb = sum(b["owners"] for b in e["k_buckets"])
            check(e["contributors"] <= kb
                  <= e["contributors"] + e["ambiguous"],
                  f"Y={Y} {name} T={tname} contributor bucket count")
            check(sum(b["owners"] for b in e["classes"]) == kb,
                  f"Y={Y} {name} T={tname} class count sum")
            if tname != "sqrt_log_Y":
                check(e["ambiguous"] == 0,
                      f"Y={Y} {name} T={tname} ambiguous != 0")
        # Exact top-owner verification: distinct qualifying primes,
        # each dividing n-a, a rough middle, aH exact vs reported.
        prev_ah = None
        for top in ca["top_owners"]:
            a, ps = top["a"], top["primes"]
            check(a > Y and gcd(a, n) == 1, f"Y={Y} top owner not rough middle")
            check(len(ps) == top["k"] == len(set(ps)),
                  f"Y={Y} top owner prime list not distinct/k")
            for p in ps:
                check(p > Y and qualifying(p, a, Y),
                      f"Y={Y} top prime not qualifying")
                check((n - a) % p == 0, f"Y={Y} top prime does not divide n-a")
            exact_ah = a * sum((Fraction(1, p) for p in ps), Fraction(0))
            check(abs(float(exact_ah) - top["ah"]) < 1e-9,
                  f"Y={Y} {name} top aH exact mismatch")
            if prev_ah is not None:
                check(exact_ah <= prev_ah + Fraction(1, 10**9),
                      f"Y={Y} {name} top owners not descending")
            prev_ah = exact_ah
        if ca["top_owners"]:
            check(abs(ca["top_owners"][0]["ah"] - ca["ah_max"]) < 1e-9,
                  f"Y={Y} {name} ah_max != top owner")
    # Active assignment dominates least, ownerwise, hence in excess.
    for tname in ("sqrt_log_Y", "1", "2", "4"):
        el = cc["assignments"]["least"]["excess"][tname]
        ea = cc["assignments"]["active"]["excess"][tname]
        check(int(ea["excess_low_scaled"]) >= int(el["excess_low_scaled"]),
              f"Y={Y} T={tname} active excess below least")


# -------------------------------------------------------------------- driver
def derive(cc):
    Y = cc["Y"]
    m_lo, m_hi = scaled_interval(cc["m_scaled_low"], cc["selected_middle"])
    out = {
        "Y": Y, "n": cc["n"], "D": cc["D"],
        "log_Y": math.log(Y), "sqrt_log_Y": cc["t_sqrt_log_Y"],
        "rough_middle": cc["rough_middle"],
        "selected_middle": cc["selected_middle"],
        "rejected_middle": cc["rejected_middle"],
        "M_low": m_lo, "M_high": m_hi, "M": (m_lo + m_hi) / 2,
        "prime_categories": {},
        "assignments": {},
    }
    for cname, c in cc["prime_categories"].items():
        lo, hi = scaled_interval(c["mass_scaled_low"], c["count"])
        out["prime_categories"][cname] = {
            "count": c["count"], "mass_low": lo, "mass_high": hi}
    for name in ("least", "active"):
        ca = cc["assignments"][name]
        mid = ca["used_by_category"]["middle"]
        own1 = ca["used_by_category"]["owner1"]
        q_lo, q_hi = scaled_interval(mid["qual_mass_scaled_low"],
                                     mid["qual_count"])
        u_lo, u_hi = scaled_interval(mid["mass_scaled_low"], mid["count"])
        o_lo, o_hi = scaled_interval(own1["mass_scaled_low"], own1["count"])
        nq_lo, nq_hi = scaled_interval(
            ca["nonqual_used_middle_mass_scaled_low"],
            ca["nonqual_used_middle_count"])
        entry = {
            "used_middle_count": mid["count"],
            "used_middle_mass": [(u_lo), (u_hi)],
            "qual_count": mid["qual_count"],
            "qual_mass": [q_lo, q_hi],
            "nonqual_used_middle_count": ca["nonqual_used_middle_count"],
            "nonqual_used_middle_mass": [nq_lo, nq_hi],
            "used_owner1_count": own1["count"],
            "used_owner1_mass": [o_lo, o_hi],
            "owners_with_h": ca["owners_with_h"],
            "owners_with_h_frac_of_selected":
                ca["owners_with_h"] / cc["selected_middle"],
            "ah_max": ca["ah_max"],
            "ah_quantiles_hpos_p50_p90_p99_p999_max":
                ca["ah_quantiles_hpos"],
            "k_distribution": ca["k_distribution"],
            "all_delay_buckets": ca["all_delay_buckets"],
            "max_first_use_log_ratio": ca["max_first_use_log_ratio"],
            "excess": {},
            "top_owners": ca["top_owners"],
        }
        for tname, e in ca["excess"].items():
            elo = int(e["excess_low_scaled"]) / SCALE
            ehi = int(e["excess_high_scaled"]) / SCALE
            ch_lo, ch_hi = scaled_interval(e["contrib_h_scaled_low"],
                                           e["contributors"])
            entry["excess"][tname] = {
                "T": e["T"], "low": elo, "high": ehi,
                "mid": (elo + ehi) / 2,
                "over_log_Y": ((elo + ehi) / 2) / math.log(Y),
                "contributors": e["contributors"],
                "ambiguous": e["ambiguous"],
                "contrib_h_mass": [ch_lo, ch_hi],
                "k_buckets": e["k_buckets"],
                "classes_pure_delay_pure_mult_mixed": e["classes"],
                "contributor_delay_buckets": e["contributor_delay_buckets"],
            }
        out["assignments"][name] = entry
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ys", default="13,17,19,23,29,31,37,41,43")
    ap.add_argument("--skip-controls", action="store_true")
    args = ap.parse_args()
    ys = [int(x) for x in args.ys.split(",") if x.strip()]
    exe = build_core()
    if not args.skip_controls:
        controls(exe)
    results = []
    for Y in ys:
        cc = run_core(exe, Y)
        validate_result(cc)
        d = derive(cc)
        results.append(d)
        el = d["assignments"]["least"]["excess"]
        ea = d["assignments"]["active"]["excess"]
        print(f"Y={Y} D={d['D']} sel_mid={d['selected_middle']} "
              f"M={d['M']:.12f} "
              f"E_sqrtlog least={el['sqrt_log_Y']['mid']:.6f} "
              f"active={ea['sqrt_log_Y']['mid']:.6f} "
              f"E1 least={el['1']['mid']:.6f} E2={el['2']['mid']:.6f} "
              f"E4={el['4']['mid']:.6f} "
              f"max_aH least={d['assignments']['least']['ah_max']:.3f} "
              f"active={d['assignments']['active']['ah_max']:.3f}")
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump({"scale": str(SCALE), "results": results}, f, indent=1)
    with open(os.path.join(HERE, "summary.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["Y", "D", "selected_middle", "rejected_middle", "M_low",
                    "M_high", "assignment", "qual_mass_low", "qual_mass_high",
                    "owners_with_h", "ah_max", "T_name", "T", "excess_low",
                    "excess_high", "contributors", "ambiguous"])
        for d in results:
            for name in ("least", "active"):
                a = d["assignments"][name]
                for tname, e in a["excess"].items():
                    w.writerow([d["Y"], d["D"], d["selected_middle"],
                                d["rejected_middle"], f"{d['M_low']:.15f}",
                                f"{d['M_high']:.15f}", name,
                                f"{a['qual_mass'][0]:.15f}",
                                f"{a['qual_mass'][1]:.15f}",
                                a["owners_with_h"], f"{a['ah_max']:.9f}",
                                tname, f"{e['T']:.12f}", f"{e['low']:.15f}",
                                f"{e['high']:.15f}", e["contributors"],
                                e["ambiguous"]])
    with open(os.path.join(HERE, "top_owners.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["Y", "assignment", "rank", "a", "k", "ah", "h",
                    "min_p", "max_delay", "primes"])
        for d in results:
            for name in ("least", "active"):
                for rank, top in enumerate(
                        d["assignments"][name]["top_owners"], 1):
                    w.writerow([d["Y"], name, rank, top["a"], top["k"],
                                f"{top['ah']:.12f}", f"{top['h']:.15f}",
                                top["min_p"], f"{top['max_delay']:.9f}",
                                " ".join(map(str, top["primes"]))])
    print("wrote results.json, summary.csv, top_owners.csv")
    print("PASS")


if __name__ == "__main__":
    main()
