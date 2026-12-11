/* Erdős 460 mixed covariance: small-p uniform row bounds (REDUCTION).
 *
 * Exact pair formula in the profinite model (see MixedSignSmallP.md):
 *   a_d = prod_{q<=d} (1-1/q), w_d = a_d/d,
 *   r_p(D) = row_p(D)/a_p
 *          = sum_{composite d<=D} (ratio_{p,d}-1) w_d,
 *   ratio = 0 (opposite parity),
 *           2 H(min(p,d)) corr (same parity, d != p),
 *   H(t) = prod_{2<q<=t} (1-1/(q-1)^2),
 *   corr = prod_{2<q<=min(p,d), q | p-d} (q-1)/(q-2).
 *   parity_C(D) = sum_{composite d<=D} eps_d w_d, eps = +1 odd, -1 even;
 *   row_2(D)/2 = -parity_C(D)/4.
 *
 * Computes, in long double, at D0 = 1000001 (odd):
 *   r_p(D0) for odd primes p <= 43 (headline p in {3,5,7,11,13},
 *   auxiliary p in {17,19,23,29,31,37,41,43} by the same method),
 *   parity_C(D0), a_{D0}, and the tail partial sum
 *   sum_{43<p<=2000001} a_p/p.
 * Then assembles the written bound (MixedSignSmallP.md) for D >= 2000001:
 *   M_D <= -parity_C(D0)/4 + a_{D0}/4 + w_{D0+1}/2     (row_2 tail)
 *          + sum_{p<=43} (a_p/p)(r_p(D0) + C_p w_{D0+1}) (uniform rows)
 *          - (1/12) sum_{43<p<=2000001} a_p/p          (strong core tail)
 * with C_p = 1/a_p - 2 H(p).  Also prints the five-prime-only version
 * of the same crude assembly, which does NOT close (adversarial ledger).
 *
 * Build: gcc -O3 -o /tmp/mixed-sign-smallp research/mixed-sign-smallp.c -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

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

    long double ap[64], Hp[64], r[64] = {0};
    for (int i = 0; i < np; i++) {
        int p = ps[i];
        long double a = 1, h = 1;
        for (int q = 2; q <= p; q++) if (is_p[q]) {
            a *= 1.0L - 1.0L / q;
            if (q > 2) h *= 1.0L - 1.0L / ((q - 1) * (q - 1));
        }
        ap[i] = a; Hp[i] = h;
    }

    long double a = 1, parityC = 0;
    for (int d = 2; d <= D0; d++) {
        if (is_p[d]) a *= 1.0L - 1.0L / d;
        if (d < 4 || is_p[d]) continue;
        long double w = a / d;
        parityC += (d % 2) ? w : -w;
        for (int i = 0; i < np; i++) {
            int p = ps[i];
            if (d % 2 == 0) { r[i] -= w; continue; }
            int m = p < d ? p : d;
            long double corr = 1, h = 1;
            for (int q = 3; q <= m; q++) if (is_p[q]) {
                h *= 1.0L - 1.0L / ((q - 1) * (q - 1));
                if ((p - d) % q == 0) corr *= (long double)(q - 1) / (q - 2);
            }
            r[i] += (2 * h * corr - 1) * w;
        }
    }
    long double aD0 = a;
    long double wnext = aD0 / (D0 + 1); /* >= w_{D0+1}, a antitone */

    printf("D0=%d D1=%d Pmax=%d\n", D0, D1, Pmax);
    printf("parity_C(D0) = %.12Lf\n", parityC);
    printf("row_2(D0)/2  = %.12Lf\n", -parityC / 4);
    printf("a_{D0}       = %.12Lf\n", aD0);
    printf("w_bound      = %.6Le\n", wnext);

    long double finite = 0, finite5 = 0;
    for (int i = 0; i < np; i++) {
        int p = ps[i];
        long double Cp = 1.0L / ap[i] - 2 * Hp[i];
        long double contrib = (ap[i] / p) * (r[i] + Cp * wnext);
        finite += contrib;
        if (p <= 13) finite5 += contrib;
        printf("p=%2d a_p=%.10Lf H_p=%.10Lf r_p(D0)=%.12Lf C_p=%.6Lf "
               "uniform_r<=%.12Lf contrib=%.12Lf\n",
               p, ap[i], Hp[i], r[i], Cp, r[i] + Cp * wnext, contrib);
    }

    long double aa = 1, tail43 = 0, tail13 = 0;
    for (int d = 2; d <= D1; d++) if (is_p[d]) {
        aa *= 1.0L - 1.0L / d;
        if (d > Pmax) tail43 += aa / d;
        if (d > 13) tail13 += aa / d;
    }
    printf("sum_{43<p<=D1} a_p/p = %.12Lf  (/12 = %.12Lf)\n",
           tail43, tail43 / 12);
    printf("sum_{13<p<=D1} a_p/p = %.12Lf  (/12 = %.12Lf)\n",
           tail13, tail13 / 12);
    printf("a_{D1} = %.12Lf\n", aa);

    long double row2bound = -parityC / 4 + aD0 / 4 + wnext / 2;
    printf("row_2(D)/2 <= %.12Lf  for D >= D0 (written tail bound)\n",
           row2bound);
    printf("finite_{p<=43} <= %.12Lf\n", finite);
    long double bound = row2bound + finite - tail43 / 12;
    printf("M_D <= %.12Lf  for D >= %d\n", bound, D1);

    long double bound5 = row2bound + finite5 - tail13 / 12;
    printf("five-prime-only crude assembly: M_D <= %.12Lf "
           "(does not close)\n", bound5);

    if (!(bound < -0.0046L)) {
        printf("FAIL: bound does not beat -0.0046\n");
        return 1;
    }
    printf("OK: bound beats -0.0046 with margin %.12Lf\n", -0.0046L - bound);
    return 0;
}
