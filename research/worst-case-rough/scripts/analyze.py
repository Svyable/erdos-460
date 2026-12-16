#!/usr/bin/env python3
"""Band-level analysis of rough_res outputs (computed evidence only).
Long bands: doubling bands with lower edge lo > (log n)^(1+delta).
Reports long-band weight vs baseline prediction, kill breakdown by least-prime killer size."""
import sys, math, glob
from collections import defaultdict

def load(files):
    cases = {}
    for fn in files:
        cur = None
        for line in open(fn):
            parts = line.split()
            if not parts: continue
            d = dict(t.split('=', 1) for t in parts[1:])
            if parts[0] == 'SUMMARY':
                cur = d; cur['bands'] = []; cases[d['label']] = cur
            elif parts[0] == 'BAND' and cur is not None:
                cur['bands'].append(d)
    return cases

def longband(c, delta):
    logn = float(c['logn']); thr = logn ** (1 + delta)
    w = p = 0.0; ks = [0.0]*5; ss = 0.0; nb = 0
    for b in c['bands']:
        if float(b['lo']) > thr:
            w += float(b['w']); p += float(b['pred']); ss += float(b['smallsurv_w']); nb += 1
            for i, k in enumerate(['kill_le_logn','kill_logn_sqrtA','kill_sqrtA_A','kill_A_2A','kill_gt_2A']):
                ks[i] += float(b[k])
    return w, p, ss, ks, nb, thr

if __name__ == '__main__':
    delta = float(sys.argv[1]); files = sys.argv[2:]
    cases = load(files)
    print(f"delta={delta}: long bands lo>(log n)^{1+delta}")
    print("label A W pred ratio_all W_long pred_long ratio_long smallsurv_long nbands | kills_long: <=logn logn..sqrtA sqrtA..A A..2A")
    for lab, c in cases.items():
        w, p, ss, ks, nb, thr = longband(c, delta)
        rl = w / p if p > 0 else float('nan')
        print(f"{lab} {c['A']} {float(c['W']):.4f} {float(c['pred']):.4f} {float(c['ratio']):.3f} {w:.4f} {p:.4f} {rl:.3f} {ss:.4f} {nb} | " + " ".join(f"{k:.4f}" for k in ks[:4]))
