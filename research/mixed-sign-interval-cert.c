/* Erdős 460 mixed covariance: rigorous interval certificate (REDUCTION).
 *
 * Replays the numeric inputs of MixedSignSmallP.md (#39) in fixed-point
 * interval arithmetic: every quantity x is an interval [lo,hi] of
 * __int128 with x in [lo/S, hi/S], S = 2^60, and every operation rounds
 * outward (floor for lo, ceil for hi).  Hence the printed final interval
 * rigorously contains the exact assembly bound
 *   row2bound + finite - tail43/12
 * of the written proof, with no floating-point rounding anywhere.
 * Interval widths stay ~1e-11 (about 1e7 ulps of 2^-60 accumulated over
 * 1e6 steps), far below the 2.5e-5 margin.  This certifies the numeric
 * inputs of #39; it does not certify the #38 core bound r_p <= -1/12
 * (inherited written-plus-computation input) and does not prove
 * Erdős 460 or R(n) -> infinity.  Label: REDUCTION.
 *
 * Build: gcc -O3 -Wall -o /tmp/mixed-sign-interval-cert \
 *          research/mixed-sign-interval-cert.c -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

typedef __int128 i128;
static const i128 S = (i128)1 << 60;

typedef struct { i128 lo, hi; } Iv;

/* floor/ceil division by a positive integer, exact for any sign. */
static i128 floordiv(i128 a, long b) {
    i128 q = a / b, r = a % b;
    if (r != 0 && ((r < 0) != (b < 0))) q--;
    return q;
}
static i128 ceildiv(i128 a, long b) {
    i128 q = a / b, r = a % b;
    if (r != 0 && ((r < 0) == (b < 0))) q++;
    return q;
}
/* floor/ceil of a / S for the rescaling after a product. */
static i128 floorS(i128 a) { /* S = 2^60, arithmetic shift floors */
    return a >> 60;
}
static i128 ceilS(i128 a) {
    i128 q = a >> 60;
    if ((a & (S - 1)) != 0) q++;
    return q;
}

static Iv iv_const(long n) { Iv r = { (i128)n * S, (i128)n * S }; return r; }
static Iv iv_add(Iv x, Iv y) { Iv r = { x.lo + y.lo, x.hi + y.hi }; return r; }
static Iv iv_sub(Iv x, Iv y) { Iv r = { x.lo - y.hi, x.hi - y.lo }; return r; }
static Iv iv_neg(Iv x) { Iv r = { -x.hi, -x.lo }; return r; }
/* multiply by exact rational num/den, den > 0 */
static Iv iv_mulrat(Iv x, long num, long den) {
    Iv r;
    if (num >= 0) {
        r.lo = floordiv(x.lo * num, den);
        r.hi = ceildiv(x.hi * num, den);
    } else {
        r.lo = floordiv(x.hi * num, den);
        r.hi = ceildiv(x.lo * num, den);
    }
    return r;
}
/* general interval product, rescaled by S; |values| <= 4 here so the
 * endpoint products stay below 2^124, inside __int128. */
static Iv iv_mul(Iv x, Iv y) {
    i128 p[4] = { x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi };
    i128 mn = p[0], mx = p[0];
    for (int i = 1; i < 4; i++) {
        if (p[i] < mn) mn = p[i];
        if (p[i] > mx) mx = p[i];
    }
    Iv r = { floorS(mn), ceilS(mx) };
    return r;
}
/* reciprocal of a positive interval: 1/x scaled is S^2 / (S x). */
static Iv iv_recip(Iv x) { /* requires x.lo > 0 */
    i128 num = S * S; /* 2^120 */
    Iv r = { num / x.hi, (num + x.lo - 1) / x.lo };
    return r;
}

static long double iv_lo_ld(Iv x) { return (long double)x.lo / (long double)S; }
static long double iv_hi_ld(Iv x) { return (long double)x.hi / (long double)S; }
static void iv_print(const char *name, Iv x) {
    printf("%-28s [%.15Lf, %.15Lf]  width %.3Le\n", name,
           iv_lo_ld(x), iv_hi_ld(x), iv_hi_ld(x) - iv_lo_ld(x));
}

int main(void) {
    const int D0 = 1000001;
    const int D1 = 2000001;
    const int Pmax = 43;
    const int N = D1;
    char *is_p = malloc(N + 1);
    memset(is_p, 1, N + 1);
    is_p[0] = is_p[1] = 0;
    for (int i = 2; (long)i * i <= N; i++)
        if (is_p[i]) for (long j = (long)i * i; j <= N; j += i) is_p[j] = 0;

    int ps[64], np = 0;
    for (int p = 3; p <= Pmax; p++) if (is_p[p]) ps[np++] = p;

    /* a_p, H(p) as intervals; H_m for every m <= Pmax likewise. */
    Iv ap[64], Hp[64], Hm[64];
    for (int m = 0; m <= Pmax; m++) {
        Iv h = iv_const(1);
        for (int q = 3; q <= m; q++) if (is_p[q]) {
            long t = (long)(q - 1) * (q - 1);
            h = iv_mulrat(h, t - 1, t);
        }
        Hm[m] = h;
    }
    for (int i = 0; i < np; i++) {
        int p = ps[i];
        Iv a = iv_const(1);
        for (int q = 2; q <= p; q++) if (is_p[q])
            a = iv_mulrat(a, q - 1, q);
        ap[i] = a;
        Hp[i] = Hm[p];
    }

    Iv a = iv_const(1), parityC = iv_const(0);
    Iv r[64];
    for (int i = 0; i < np; i++) r[i] = iv_const(0);
    for (int d = 2; d <= D0; d++) {
        if (is_p[d]) a = iv_mulrat(a, d - 1, d);
        if (d < 4 || is_p[d]) continue;
        Iv w = iv_mulrat(a, 1, d);
        parityC = iv_add(parityC, (d % 2) ? w : iv_neg(w));
        for (int i = 0; i < np; i++) {
            int p = ps[i];
            if (d % 2 == 0) { r[i] = iv_sub(r[i], w); continue; }
            int m = p < d ? p : d;
            Iv corr = iv_const(1);
            for (int q = 3; q <= m; q++) if (is_p[q] && (p - d) % q == 0)
                corr = iv_mulrat(corr, q - 1, q - 2);
            /* coeff = 2*H(m)*corr - 1 */
            Iv coeff = iv_sub(iv_mulrat(iv_mul(Hm[m], corr), 2, 1),
                              iv_const(1));
            r[i] = iv_add(r[i], iv_mul(coeff, w));
        }
    }
    Iv aD0 = a;
    Iv wnext = iv_mulrat(aD0, 1, D0 + 1); /* >= w_{D0+1}, a antitone */

    printf("D0=%d D1=%d Pmax=%d  (fixed-point intervals, S=2^60)\n",
           D0, D1, Pmax);
    iv_print("parity_C(D0)", parityC);
    iv_print("a_{D0}", aD0);
    iv_print("w_bound", wnext);

    Iv finite = iv_const(0), finite5 = iv_const(0);
    for (int i = 0; i < np; i++) {
        int p = ps[i];
        Iv Cp = iv_sub(iv_recip(ap[i]), iv_mulrat(Hp[i], 2, 1));
        Iv uniform = iv_add(r[i], iv_mul(Cp, wnext));
        Iv contrib = iv_mul(iv_mulrat(ap[i], 1, p), uniform);
        finite = iv_add(finite, contrib);
        if (p <= 13) finite5 = iv_add(finite5, contrib);
        char buf[64];
        snprintf(buf, sizeof buf, "r_%d(D0)", p);
        iv_print(buf, r[i]);
        snprintf(buf, sizeof buf, "uniform r_%d <=", p);
        iv_print(buf, uniform);
    }

    Iv aa = iv_const(1), tail43 = iv_const(0), tail13 = iv_const(0);
    for (int d = 2; d <= D1; d++) if (is_p[d]) {
        aa = iv_mulrat(aa, d - 1, d);
        if (d > Pmax) tail43 = iv_add(tail43, iv_mulrat(aa, 1, d));
        if (d > 13) tail13 = iv_add(tail13, iv_mulrat(aa, 1, d));
    }
    iv_print("sum_{43<p<=D1} a_p/p", tail43);
    iv_print("sum_{13<p<=D1} a_p/p", tail13);

    /* row2bound = -parityC/4 + aD0/4 + wnext/2 */
    Iv row2bound = iv_add(iv_add(iv_mulrat(iv_neg(parityC), 1, 4),
                                 iv_mulrat(aD0, 1, 4)),
                          iv_mulrat(wnext, 1, 2));
    iv_print("row_2(D)/2 bound", row2bound);
    iv_print("finite_{p<=43}", finite);

    Iv bound = iv_sub(iv_add(row2bound, finite), iv_mulrat(tail43, 1, 12));
    iv_print("M_D bound (D>=D1)", bound);
    Iv bound5 = iv_sub(iv_add(row2bound, finite5), iv_mulrat(tail13, 1, 12));
    iv_print("five-prime assembly", bound5);

    /* Rigorous assertions, exact integer comparisons against S. */
    int ok = 1;
    /* bound.hi < -0.0046  <=>  bound.hi * 10000 < -46 * S */
    if (!(bound.hi * 10000 < -46 * S)) { ok = 0; printf("FAIL bound\n"); }
    /* the three rounded inputs of mixed_neg_of_small_p */
    if (!(row2bound.hi * 100000 <= 9219 * S)) { ok = 0; printf("FAIL row2\n"); }
    if (!(finite.hi * 100000 <= -8826 * S)) { ok = 0; printf("FAIL finite\n"); }
    if (!(iv_mulrat(tail43, 1, 12).lo * 100000 >= 854 * S)) {
        ok = 0; printf("FAIL tail\n");
    }
    /* five-prime crude assembly does not close: its lower end is > 0 */
    if (!(bound5.lo > 0)) { ok = 0; printf("FAIL five-prime sign\n"); }
    /* headline uniform row bounds, rounded as in MixedSignSmallP.md */
    static const struct { int p; long num; } head[] = {
        {3, -2206}, {5, -3660}, {7, -3788}, {11, -3929}, {13, -3883}
    };
    for (unsigned k = 0; k < sizeof head / sizeof head[0]; k++) {
        for (int i = 0; i < np; i++) if (ps[i] == head[k].p) {
            Iv Cp = iv_sub(iv_recip(ap[i]), iv_mulrat(Hp[i], 2, 1));
            Iv uniform = iv_add(r[i], iv_mul(Cp, wnext));
            if (!(uniform.hi * 10000 <= head[k].num * S)) {
                ok = 0; printf("FAIL headline p=%d\n", head[k].p);
            }
        }
    }
    if (!ok) return 1;
    printf("OK: interval certificate beats -0.0046 rigorously; "
           "margin >= %.12Lf\n", -0.0046L - iv_hi_ld(bound));
    return 0;
}
