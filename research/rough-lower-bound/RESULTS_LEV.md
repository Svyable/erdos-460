# Lemma LEV test: results, scored against PREDICTIONS_LEV.md

Reproduce: gcc -O2 -o rosser rosser.c -lm; gcc -O2 -o rosser_big rosser_big.c -lm;
python3 run_lev.py (Part A, about 10 min); python3 analyze_lev.py; python3 analyze_lev2.py (Q4/Q5 and Part C);
python3 run_lev_big.py (Part B, a few seconds). Raw data: lev_raw.txt, lev_rows.json, lev_small_raw.txt, lev_big.json.

Columns: main = A·Σλ⁻_d/d; R = remainder ℛ_k(n); S = #{m ∈ I : (m, P(2A)) = 1}; "vac" = runs with main + R ≤ 0
(sieve lower bound vacuous).

## Scorecard

| id | prediction | outcome |
|---|---|---|
| Q1 | Σθ ≤ S always | **held** (0 violations in 720 + 450 + 285 runs) |
| Q2 | median abs(R)/√A in [0.3, 3], no growth | **falsified on the low side**: 0.10–0.25 (Part A), 0.10–0.34 (Part B); no growth |
| Q3 | ≥ 90% random have abs(R) < main/2 for A ≥ 3000 | **held** (100%) |
| Q4 | primorial median within 3× of random | **held** (ratios 0.34–2.56; 0.34 is borderline) |
| Q5 | adversary (primes ≤ 31) below random p10 at target; inside p5–p95 elsewhere | **falsified both ways**: no detectable effect at the target (S below p10 in 2/5 runs, R in 1/5); 0–2 of 10 outside p5–p95 per scale, about what chance gives |
| Q6 | η = 1/4 vs 1/2: abs(R) within 2×; main smaller | **held** (ratios 0.87–1.27) |
| B1 | random huge n: abs(R)/√A in [0.05, 0.5], no vacuous runs | **held** |
| B2 | advBand at A = 1000: S ≤ 0.25× random median (100 digits), ≤ 0.7× (30 digits) | **falsified as stated**. 100 digits: S = 24, 18, 16 against median 74 (0.32, 0.24, 0.22). 30 digits: 47, 61, 57 (only 1 of 3 ≤ 51.8). The bound **is vacuous** at 100 digits (R = −55 to −66 against main 45.6) |
| B3 | advBand spill-over at A ≥ 5000 at most 1 per scale | **held** (60 digits: one exception each at A = 10⁴ and 2·10⁴) |
| B4 | primorial excess at 100 digits on a majority of scales | **held** (4 of 5 scales) |

## Part A: n ∈ [10¹², 2·10¹²]

```
Q1 sanity: runs with sum theta > S: 0 of 720

=== eta = 0.50 (level D = A^2.50, z = 2A, interval length A, n in [1e12, 2e12]) ===
    A   main  A/logA | random(30): med|R| med|R|/sqrtA med|R|/(A/logA) frac(|R|<main/2) R[p10,p90]  S[p10,p90] med|Rsmall| med|Rlarge| | primorial med|R|/(A/logA) | adv1000 R (S) | advMulti R (S)
  1000   45.6  144.8 |    5.4  0.17  0.037 1.00 [  -6.7,  11.5] [  68,  80]    5.0    4.8 |  0.046 | 1(73) 6(70) -3(66) -2(69) -13(59) | 3(69) 2(74) -1(64) -6(65) 4(71)
  1500   64.7  205.1 |    9.7  0.25  0.047 1.00 [ -10.8,  14.4] [  99, 115]    4.5    8.8 |  0.057 | -16(93) 0(98) 9(107) -1(105) -12(90) | -4(102) -7(109) 6(103) -9(93) 16(111)
  2000   83.2  263.1 |    8.5  0.19  0.032 1.00 [ -10.3,  10.8] [ 126, 144]    8.1   10.5 |  0.031 | -5(133) 12(140) 21(143) 16(141) 11(132) | -7(143) -6(140) -1(138) 10(136) 14(142)
  3000  118.6  374.7 |    7.5  0.14  0.020 1.00 [ -11.1,  18.5] [ 186, 203]    9.0   11.0 |  0.034 | 25(209) 17(213) 13(189) 16(198) 15(207) | -6(195) 4(196) -2(205) 1(203) 8(200)
  5000  185.4  587.0 |   12.4  0.18  0.021 1.00 [ -18.6,  21.1] [ 288, 318]   11.6   14.0 |  0.030 | -2(315) -8(310) -14(287) -17(299) -14(293) | 8(301) 4(304) 3(301) -8(307) 35(321)
  7000  249.8  790.6 |    9.8  0.12  0.012 1.00 [ -24.9,  26.7] [ 403, 427]   11.7   20.0 |  0.009 | 19(426) 23(433) -24(404) -3(427) 5(398) | -13(415) -19(401) 12(421) -15(402) 25(422)
 10000  343.4 1085.7 |   17.0  0.17  0.016 1.00 [ -22.6,  29.7] [ 557, 588]   14.7   19.5 |  0.015 | 9(580) -12(562) -14(570) -6(582) 35(572) | 18(585) 8(569) -8(579) -22(555) -3(577)
 20000  638.1 2019.5 |   16.5  0.12  0.008 1.00 [ -35.1,  33.5] [1049,1096]   21.5   32.0 |  0.015 | 2(1091) -11(1051) 7(1075) -13(1059) -2(1064) | 24(1089) -6(1070) -5(1069) -75(1033) 27(1091)

=== eta = 0.25 (level D = A^2.25, z = 2A, interval length A, n in [1e12, 2e12]) ===
    A   main  A/logA | random(30): med|R| med|R|/sqrtA med|R|/(A/logA) frac(|R|<main/2) R[p10,p90]  S[p10,p90] med|Rsmall| med|Rlarge| | primorial med|R|/(A/logA) | adv1000 R (S) | advMulti R (S)
  1000   32.8  144.8 |    5.0  0.16  0.035 1.00 [ -10.8,  11.2] [  68,  80]    5.0    3.6 |  0.040 | 0(73) -1(70) -6(66) -5(69) -16(59) | -4(69) 1(74) -10(64) -2(65) 1(71)
  1500   46.0  205.1 |    9.5  0.25  0.046 1.00 [ -13.1,  15.1] [  99, 115]    4.5    9.0 |  0.029 | -20(93) 0(98) 4(107) 6(105) -19(90) | -5(102) -7(109) -3(103) -7(93) 1(111)
  2000   58.8  263.1 |    7.8  0.17  0.030 1.00 [ -10.1,  12.3] [ 126, 144]    8.1   10.5 |  0.045 | -5(133) 7(140) 19(143) 25(141) 13(132) | 7(143) -4(140) 2(138) 6(136) 6(142)
  3000   82.9  374.7 |    9.5  0.17  0.025 1.00 [ -15.0,  11.8] [ 186, 203]    9.0    8.4 |  0.024 | 26(209) 23(213) 16(189) 9(198) 22(207) | -9(195) 3(196) -8(205) 21(203) 1(200)
  5000  128.3  587.0 |   13.0  0.18  0.022 1.00 [ -26.4,  20.0] [ 288, 318]   11.6   17.1 |  0.057 | -12(315) -26(310) -27(287) -3(299) -5(293) | 14(301) -1(304) -8(301) -8(307) 32(321)
  7000  172.3  790.6 |   12.5  0.15  0.016 1.00 [ -21.6,  30.0] [ 403, 427]   11.7   24.4 |  0.005 | -2(426) 16(433) -19(404) -1(427) 16(398) | -5(415) -29(401) -2(421) -12(402) 4(422)
 10000  235.8 1085.7 |   15.0  0.15  0.014 1.00 [ -17.0,  32.3] [ 557, 588]   14.7   23.3 |  0.019 | 11(580) 0(562) -20(570) -15(582) 33(572) | 22(585) 10(569) -9(579) -27(555) -3(577)
 20000  434.3 2019.5 |   14.3  0.10  0.007 1.00 [ -29.3,  40.6] [1049,1096]   21.5   34.8 |  0.010 | 15(1091) -21(1051) -2(1075) 5(1059) -2(1064) | 33(1089) -0(1070) 4(1069) -46(1033) 66(1091)

Runs where the sieve lower bound main+R is <= 0 (vacuous at that scale):
  eta=0.50 random       0 / 240   at A in []
  eta=0.50 primorial    0 /  40   at A in []
  eta=0.50 adv1000      0 /  40   at A in []
  eta=0.50 advMulti     0 /  40   at A in []
  eta=0.25 random       0 / 240   at A in []
  eta=0.25 primorial    0 /  40   at A in []
  eta=0.25 adv1000      0 /  40   at A in []
  eta=0.25 advMulti     0 /  40   at A in []

Q6: median|R| ratio eta0.25/eta0.5 and main ratio per A (random):
  A=  1000 |R| ratio 0.93  main 32.8 vs 45.6
  A=  1500 |R| ratio 0.98  main 46.0 vs 64.7
  A=  2000 |R| ratio 0.92  main 58.8 vs 83.2
  A=  3000 |R| ratio 1.27  main 82.9 vs 118.6
  A=  5000 |R| ratio 1.05  main 128.3 vs 185.4
  A=  7000 |R| ratio 1.27  main 172.3 vs 249.8
  A= 10000 |R| ratio 0.88  main 235.8 vs 343.4
  A= 20000 |R| ratio 0.87  main 434.3 vs 638.1
Q4 primorial/random median |R| ratio per A:
 eta 0.5 ['1000:1.23', '1500:1.21', '2000:0.96', '3000:1.68', '5000:1.40', '7000:0.69', '10000:0.98', '20000:1.87']
 eta 0.25 ['1000:1.15', '1500:0.63', '2000:1.51', '3000:0.93', '5000:2.56', '7000:0.34', '10000:1.34', '20000:1.37']
Q5 adversarial R values outside the random [p5,p95] at A>=5000; and at A=1000 vs random p10:
 eta 0.50 A=1000 random p10: R -6.7 S 67.8 | adv1000 below p10: R 1/5, S 2/5
 eta 0.50 A=5000 [-29.9,27.8] outside: [('advMulti', 34.6)]
 eta 0.50 A=7000 [-33.5,33.4] outside: []
 eta 0.50 A=10000 [-24.4,32.3] outside: [('adv1000', 34.6)]
 eta 0.50 A=20000 [-54.6,46.6] outside: [('advMulti', -75.1)]
 eta 0.25 A=1000 random p10: R -10.8 S 67.8 | adv1000 below p10: R 1/5, S 2/5
 eta 0.25 A=5000 [-31.2,29.8] outside: [('advMulti', 31.7)]
 eta 0.25 A=7000 [-25.9,34.9] outside: [('advMulti', -29.3)]
 eta 0.25 A=10000 [-21.0,37.6] outside: [('advMulti', -26.8)]
 eta 0.25 A=20000 [-35.9,50.9] outside: [('advMulti', -46.3), ('advMulti', 65.7)]

Small scales, eta=0.5: median S, median R, and #runs where main+R<=0 (vacuous)
A=   4 main= -0.04 A/logA=   2.9 | rand S=1 R=0.0 vac=24/30 | prim S=0 R=0.0 vac=5/5 | adv1 S=0 R=0.0 vac=5/5 | advM S=1 R=0.0 vac=5/5 |
A=   8 main=  0.89 A/logA=   3.8 | rand S=2 R=0.1 vac=8/30 | prim S=0 R=-0.9 vac=5/5 | adv1 S=0 R=-0.9 vac=5/5 | advM S=1 R=-0.9 vac=5/5 |
A=  12 main=  1.15 A/logA=   4.8 | rand S=2 R=-0.1 vac=7/30 | prim S=0 R=-1.1 vac=5/5 | adv1 S=2 R=0.9 vac=0/5 | advM S=2 R=-0.1 vac=0/5 |
A=  16 main=  1.58 A/logA=   5.8 | rand S=3 R=0.4 vac=5/30 | prim S=0 R=-1.6 vac=5/5 | adv1 S=2 R=0.4 vac=0/5 | advM S=3 R=1.4 vac=0/5 |
A=  24 main=  2.05 A/logA=   7.6 | rand S=3 R=-0.0 vac=3/30 | prim S=4 R=1.0 vac=0/5 | adv1 S=2 R=-2.0 vac=5/5 | advM S=5 R=-0.0 vac=1/5 |
A=  32 main=  2.75 A/logA=   9.2 | rand S=4 R=0.3 vac=4/30 | prim S=7 R=3.3 vac=0/5 | adv1 S=6 R=1.3 vac=0/5 | advM S=4 R=0.3 vac=0/5 |
A=  64 main=  4.70 A/logA=  15.4 | rand S=7 R=0.3 vac=0/30 | prim S=11 R=5.3 vac=0/5 | adv1 S=9 R=3.3 vac=0/5 | advM S=7 R=-1.7 vac=0/5 |
A= 128 main=  8.21 A/logA=  26.4 | rand S=13 R=-0.2 vac=0/30 | prim S=16 R=4.8 vac=0/5 | adv1 S=13 R=-0.2 vac=0/5 | advM S=11 R=-3.2 vac=0/5 |
A= 256 main= 14.48 A/logA=  46.2 | rand S=23 R=1.5 vac=0/30 | prim S=25 R=3.5 vac=0/5 | adv1 S=19 R=-4.5 vac=0/5 | advM S=23 R=1.5 vac=0/5 |
A= 512 main= 25.96 A/logA=  82.1 | rand S=40 R=-1.0 vac=0/30 | prim S=39 R=-3.0 vac=0/5 | adv1 S=43 R=2.0 vac=0/5 | advM S=45 R=3.0 vac=0/5 |
```

## Part B: 30, 60 and 100 digits (η = 1/2)

```
info: {30: {'y': 73, 'primes': 21, 'advBand_uncovered': 94, 'random_expect': 126.0}, 60: {'y': 151, 'primes': 36, 'advBand_uncovered': 56, 'random_expect': 109.9}, 100: {'y': 241, 'primes': 53, 'advBand_uncovered': 25, 'random_expect': 100.8}}
Q1 sanity sum theta <= S violations: 0

== 30 digits (y = 73) ==  A main | random: medS [minR,maxR] med|R|/sqrtA vac | primorial S (R) | advBand S (R) | advMulti S (R)
  1000   45.6 |    74 [  -4.6,  13.4]  0.17 0 | 77(9) 81(7) 70(10) | 47(-34) 61(-20) 57(-17) | 54(-18) 56(-28) 62(-8)
  2000   83.2 |   136 [ -25.2,  11.8]  0.17 0 | 138(8) 137(13) 128(-2) | 148(12) 146(9) 142(4) | 132(-8) 133(-9) 140(8)
  5000  185.4 |   303 [ -18.4,  42.6]  0.11 0 | 293(-3) 281(-21) 280(-17) | 315(25) 304(3) 312(7) | 299(11) 303(-17) 293(3)
 10000  343.4 |   558 [ -31.4,  49.6]  0.15 0 | 541(-26) 521(-36) 540(-48) | 559(-5) 572(10) 547(-2) | 563(8) 554(-4) 547(-48)
 20000  638.1 |  1058 [ -52.1,  48.9]  0.15 0 | 1070(20) 1059(-9) 1046(-52) | 1034(-14) 1069(38) 1044(13) | 1060(-11) 1075(25) 1083(42)

== 60 digits (y = 151) ==  A main | random: medS [minR,maxR] med|R|/sqrtA vac | primorial S (R) | advBand S (R) | advMulti S (R)
  1000   45.6 |    73 [ -14.6,   3.4]  0.11 0 | 91(31) 88(33) 98(36) | 40(-40) 38(-48) 39(-37) | 43(-41) 42(-33) 50(-20)
  2000   83.2 |   138 [ -11.2,  20.8]  0.18 0 | 148(23) 147(32) 163(48) | 149(10) 132(-7) 141(8) | 117(-19) 120(-21) 115(-34)
  5000  185.4 |   308 [ -24.4,  36.6]  0.15 0 | 327(51) 312(11) 319(42) | 308(9) 307(18) 322(25) | 310(5) 298(-27) 301(-8)
 10000  343.4 |   568 [ -23.4,  43.6]  0.14 0 | 516(-27) 520(-32) 529(-1) | 557(3) 538(-57) 570(8) | 565(22) 539(-31) 580(29)
 20000  638.1 |  1052 [ -39.1,  26.9]  0.14 0 | 954(-83) 949(-51) 978(-58) | 1050(16) 1016(-67) 1054(-20) | 1056(-39) 1049(-25) 1027(-15)

== 100 digits (y = 241) ==  A main | random: medS [minR,maxR] med|R|/sqrtA vac | primorial S (R) | advBand S (R) | advMulti S (R)
  1000   45.6 |    74 [ -10.6,   4.4]  0.11 0 | 98(44) 97(44) 106(49) | 24(-55) 18(-60) 16(-66) | 37(-54) 29(-57) 34(-37)
  2000   83.2 |   134 [ -19.2,  27.8]  0.34 0 | 159(46) 161(53) 156(45) | 141(7) 139(11) 138(10) | 110(-34) 99(-53) 110(-40)
  5000  185.4 |   304 [ -17.4,  25.6]  0.15 0 | 337(72) 340(76) 358(99) | 296(-9) 308(-11) 308(-1) | 302(19) 297(-13) 311(26)
 10000  343.4 |   565 [ -30.4,  37.6]  0.20 0 | 564(51) 595(86) 595(77) | 554(-25) 578(5) 555(-24) | 553(-39) 539(-17) 552(-12)
 20000  638.1 |  1049 [ -24.1,  44.9]  0.10 0 | 1025(55) 1018(15) 991(-9) | 1060(-6) 1059(17) 1063(43) | 1049(-13) 1031(-40) 1029(-6)
```
