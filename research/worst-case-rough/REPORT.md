# Worst-case rough sums for Erdős 460 (i)/(iii): adversarial constructions

Status: computed evidence only. Nothing here is a proof, and nothing is machine-checked.
A stall on the families tested would be a lead toward a bounded subsequence, not a disproof.
Growth on these families only rules out these constructions, not the possibility that some other n is worse.
No novelty or priority claim.

## Definitions (FC, `FC460Challenge.lean`)

With `includeZero = true`: a in [1, n) is rough iff no prime p <= a divides n - a.
Rough a are always greedy-selected: a shared prime p with n - b, b < a (including b = 0),
would divide a - b <= a. So the rough weight is computed by sieving, with no greedy scan.
Checks: `checks/`.
- `greedy.c` matches a literal gcd implementation of the FC definition for 2 <= n < 400 (0 mismatches).
- selected(true, 6) = {1, 5}, as in `GreedyScanTests.lean`.
- Every rough a was selected (`rough_not_selected = 0`) in every greedy run.
- `rough_single` band output matches brute force (`brute.py`).
- The exhaustive scan matches `rough_res` on samples.
- Plateau controls hold: at n = kP the rough weight for a <= y is 1, and at n = kP+1 the weight for a <= y+1 is 3/2.

The other chat already ran the structured sweeps (P, P+1, 2P, 3P through 59#), the exact pair-probability
baseline, and a greedy replay to 29,099,070. Those are not repeated here as claims. The structured table
below is my own independent recomputation, used as the baseline for the adversarial comparison.

## Predictions stated before computing

- **H1 (CRT budget).** Residues mod p can be chosen freely only for primes p up to about log n.
  A prime kills a 1/p fraction of any band with A >> p, whatever its residue.
  Prediction: adversarial n gain nothing on bands from (log n)^1.5 to n^(1/4),
  and the weight there tracks the random baseline sum_a (1/a) prod_{p<=a}(1-1/p).
  Falsifier: a family whose long-band weight / baseline is <= 0.5 consistently across sizes.
  "Consistently below" is read as <= 0.8 across sizes; values in [0.8, 1.2] count as tracking.
- **Shift.** Suppressing early bands only moves weight into the next bands (primorial rebound), and later bands return to baseline.
- **Large primes.** Primes in (A, 2A] kill at most one a per band. They do not line up with the small-prime survivors better than chance.
- **Covering program.** The exact minimum over residues mod p <= y of the small-prime survivor weight is close to the greedy/primorial constructions, and above the LP relaxation.

## Key table: primorials, full sums (greedy)

| family | n | total | rough | proper | log log n |
|---|---|---|---|---|---|
| 11# | 2310 | 1.962582 | 1.762276 | 0.200306 | 2.047 |
| 13# | 30030 | 2.068504 | 1.809063 | 0.259441 | 2.333 |
| 17# | 510510 | 2.198951 | 1.973511 | 0.225440 | 2.576 |
| 19# | 9699690 | 2.283146 | 2.048932 | 0.234214 | 2.778 |
| 23# | 223092870 | 2.401786 | 2.126273 | 0.275513 | 2.956 |

The rough sum keeps rising slowly along primorials. It does not stall in this range.

## Adversarial constructions, truncated at A = n^(1/4)

Constructions (`construct.py`): primorial; greedy residue choice prime by prime (ascending and descending);
random residues plus greedy repair; random n as controls. n is lifted into [Q, 2Q), Q = y#.
Lift search over k in n = n0 + kQ minimises the long-band weight (`extra.py`).

| y | construction | n | W(a<=n^1/4) | baseline | W/baseline | long-band ratio (lo > (log n)^1.5) |
|---|---|---|---|---|---|---|
| 47 | primorial | 614889782588491410 | 1.6334 | 2.4522 | 0.666 | 1.000 |
| 47 | greedy | 698748679943261640 | 1.5808 | 2.4540 | 0.644 | 0.975 |
| 47 | random repair | 745498276569356310 | 1.5969 | 2.4549 | 0.650 | 0.972 |
| 53 | primorial | 32589158477190044730 | 1.6882 | 2.5042 | 0.674 | 0.990 |
| 53 | greedy | 44355923243726151750 | 1.6240 | 2.5080 | 0.647 | 1.001 |
| 53 | random repair | 49262183676052104450 | 1.6553 | 2.5093 | 0.660 | 1.015 |
| 59 | primorial | 1922760350154212639070 | 1.7159 | 2.5529 | 0.672 | 0.985 |
| 59 | greedy | 2358186175124219327580 | 1.6646 | 2.5553 | 0.651 | 1.007 |
| 59 | random repair | 2688523698730652230140 | 1.6632 | 2.5568 | 0.650 | 1.005 |
| 59 | random n (3 samples) | ~2e21 | 2.37-2.87 | ~2.56 | 0.93-1.12 | 0.98-1.02 |

The adversarial constructions beat random n on the full truncated weight, by about 0.05-0.1.
All of that gain sits in the early and middle bands. On the long bands every construction lands within
about 5% of the baseline. The best lift-search long-band ratios were 0.957 (y=41) and 0.965 (y=43).

Structured families beyond plain CRT (`structured.py`, `extra.py`): kP, kP±1, lcm(1..y)+c, y!+c (y <= 29),
squares near Q, and primorial squares. None beats the primorial-type constructions on the long bands.
Factorial long-band ratios are 0.978-1.063. Squares and random n sit near 1.
P-1 has a *larger* total truncated weight (ratio about 1.25), not a smaller one.

H1 is **not falsified** by any family tested.

## Band profile: where suppression goes (59#)

| band (lo, hi] | primorial w/baseline | greedy w/baseline |
|---|---|---|
| (33, 64] | 0.16 | 0.00 |
| (65, 128] | 1.69 | 0.56 |
| (129, 256] | 1.45 | 0.71 |
| (257, 512] | 1.15 | 1.06 |
| (513, 1024] | 0.96 | 1.01 |
| (1025, 2048] and later | 0.93-1.01 | 0.98-1.03 |

The primorial kills a <= y completely, then overshoots the baseline in the next two bands.
That is the "moved later" effect. The greedy residues spread the suppression more evenly over a up to about 256.
From about 512 on, both track the baseline. So suppressing early bands moves weight later, and does not remove it.

Kills by least-killer prime size, long bands: primes <= log n carry almost all kills.
The ranges (log n, sqrt A], (sqrt A, A] and (A, 2A] contribute small amounts.
See the kill columns in `data/longband_d05.txt`.

## Alignment of large primes (`align.c`, `data/align_*.txt`)

Among the small-prime survivors in each band, primes in (A, 2A] kill only a handful.
For 59#, band (65536, 131072]: 97 of 9141 small-prime survivors for the primorial, 102 of 9090 for greedy.
The final survivor fraction follows the expected log(log n)/log A scale. No alignment beyond chance was seen.

## Exhaustive block minima, all n <= 2*10^7 (`scan_min.c`, `blockmin.py`)

The minima are of W4(n) = rough weight over a <= n^(1/4) and W3(n) over a <= n^(1/3), per dyadic block.

| block | min W4 | argmin | min W4 / baseline | min W3 | argmin |
|---|---|---|---|---|---|
| [2^18, 2^19) | 1.0961 | 510510 | 0.602 | 1.2623 | 267960 |
| [2^20, 2^21) | 1.1284 | 1531530 | 0.604 | 1.2832 | 1692600 |
| [2^22, 2^23) | 1.1787 | 4594590 | 0.618 | 1.3246 | 4199580 |
| [2^23, 2^24) | 1.1833 | 13273260 | 0.609 | 1.3515 | 10598280 |
| [2^24, 2*10^7] | 1.2064 | 17805480 | 0.618 | 1.3563 | 17805480 |

The argmins are smooth, highly divisible numbers (multiples of primorials or lcms).
Fits over blocks with hi >= 2^10:
- min W4: 0.280 log log + 0.382 (rms 0.026), or 0.670 log log log + 0.471 (rms 0.029).
- min W3: 0.416 log log + 0.177 (rms 0.015), or 1.012 log log log + 0.295 (rms 0.015).

The range of log log n is too short to separate the two fits. Both minima rise slowly.
These are truncated weights, not the full rough or total sums.

## Adversary's dual: covering program (`cover_lp.py`)

Program: choose one residue per prime p <= y to minimise the weight of a <= X = floor(Q^(1/4))
that survive all primes p <= min(a, y). Solved exactly as a MILP (HiGHS) and as its LP relaxation.

| y | X | MILP optimum | LP relaxation | primorial (r_p = 0) | status |
|---|---|---|---|---|---|
| 13 | 13 | 1.0000 | 1.0000 | 1.0000 | optimal |
| 17 | 26 | 1.0961 | 1.0894 | 1.0961 | optimal |
| 19 | 55 | 1.2164 | 1.1356 | 1.2250 | optimal |
| 23 | 122 | 1.3216 | 1.1576 | 1.3508 | optimal |
| 29 | 283 | 1.4159 | 1.1639 | 1.4760 | optimal |
| 31 | 669 | 1.5097 | 1.1703 | 1.5753 | optimal |
| 37 | 1650 | 1.6198 | 1.1732 | 1.6756 | optimal |
| 41 | 4176 | 1.7222 | 1.1740 | 1.7775 | optimal (gap 9e-5) |
| 43 | 10694 | 1.9665 (incumbent) | 1.1729 | 1.8809 | **incomplete**: time limit, bound 1.373 |

The exact optimum improves on the primorial only slightly, by 0.01-0.07.
The optimal residues keep r_p = 0 for the smallest primes and shift a few later ones.
The LP relaxation falls well below the integer optimum, and the gap grows with y.
So the relaxation is not a useful guide to what an integer adversary can achieve.

Dual weights of the LP coverage constraints are in `data/cover_lp_results.txt`.
The dual of a is at most 1/a, and it equals 1/a exactly when the LP leaves a fully surviving.
For y = 41, the a with dual = 1/a are 1, 2, 3 and then mostly large a (from about 359 up to X).
The small a from 4 to about 300 have fractional duals, well below 1/a. They are the ones the relaxation covers cheaply.
The large a carry dual weight near 1/a, meaning the relaxation cannot push their survival down.
That matches H1: the gain is confined to small a.

The MILP optima, evaluated as actual integers n with all primes (not just p <= y), give full truncated W
between 1.28 and 1.66 for y = 23..43, and long-band ratios 0.911-1.043 (`data/milp_full_eval.txt`).

## Verdict (computed evidence only)

- No construction tested produced a bounded rough sum, or a long-band weight consistently below the baseline.
- The adversary's advantage is real but confined to a up to a few hundred. It comes from choosing residues mod small primes.
- Beyond about (log n)^1.5 the weight tracks the random baseline, which grows like the sum over bands of about c/log A.
- This supports H1 on the tested range and points a proof of (iii) at the long bands (log n)^{1+delta} < a <= n^eps.
  There the enemy controls only primes up to about log n.
- The exhaustive truncated minima up to 2*10^7 also rise slowly, and their argmins are smooth numbers.
- Limits: sizes only up to 59# for constructions, 2*10^7 for the exhaustive scan, and y = 41 for the exact covering program.
  y = 43 is incomplete.

## Files

- `scripts/`: C and Python sources. Build with `gcc -O3 -fopenmp`.
- `data/`: raw outputs and tables.
- `checks/`: cross-checks.
