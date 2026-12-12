/* Erdős 460 mixed covariance: rigorous interval certificate for the
 * #38 core bound inputs (REDUCTION).
 *
 * Replays research/mixed-sign-ec-bound.py (the E_C(D) <= 0.147078
 * expansion bound for D > 100, parity_C(99), and the small-D crude
 * check) in fixed-point interval arithmetic: every quantity x is an
 * interval [lo,hi] of __int128 with x in [lo/S, hi/S], S = 2^60, and
 * every operation rounds outward.  No floating point in the
 * certificate path (long double only formats the printout and seeds
 * integer square roots, which are then adjusted exactly).
 *
 * Two deliberate strengthenings over the float script, both removing
 * transcendental inputs:
 *  - tail L > 101 prime part uses a_{L-1} <= a_101 (a decreasing,
 *    a_101 interval-computed) instead of a_{L-1} <= 1/ln L;
 *  - sqrt factors in the s > 200000 tail use exact integer
 *    ceil/floor square-root bounds at scale 10^6.
 *
 * Assertions (exact integer comparisons against S):
 *  parity_C(99) <= -0.247,  E_C <= 0.148 (D > 100),
 *  parity_C(99) + E_C <= -1/12,  small-D crude core <= -0.12
 *  for 6 <= D <= 100 (D = 4,5 give exactly -1/12, checked in Lean),
 *  a_{2000000} < 0.039 (prime tail input).
 * This certifies the numeric inputs of MixedSignCoreBound.md; the
 * expansion identity and block/deficit lemmas are the written proof
 * there (elementary pieces in MixedSignCoreBound.lean), and the
 * reflected Lean assembly checker is in MixedSignIntervalCert.lean.
 * It does not prove Erdős 460 or R(n) -> infinity.  Label: REDUCTION.
 *
 * Build: gcc -O3 -Wall -o /tmp/mixed-sign-core-interval-cert \
 *          research/mixed-sign-core-interval-cert.c -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

typedef __int128 i128;
static const i128 S = (i128)1 << 60;

typedef struct { i128 lo, hi; } Iv;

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
/* Exact floor/ceil of a*b/S with a 256-bit intermediate.
 * Endpoint magnitudes reach ~126*S (the prod_sqrt tail factor), so
 * the naive __int128 product a*b overflows (126*S * 1.12*S > 2^127);
 * signed overflow there would silently corrupt the min/max and
 * underestimate the tail.  Split magnitudes into 64-bit limbs,
 * form the full 256-bit product, shift right by 60, and abort
 * loudly if the rescaled result ever leaves __int128 range. */
typedef unsigned __int128 u128;
static u128 abs128(i128 a) {
    return a < 0 ? (u128)(-(a + 1)) + 1 : (u128)a;
}
static i128 mulS_round(i128 a, i128 b, int ceil_mode) {
    int neg = (a < 0) != (b < 0);
    u128 ma = abs128(a), mb = abs128(b);
    unsigned long long a0 = (unsigned long long)ma, a1 = (unsigned long long)(ma >> 64);
    unsigned long long b0 = (unsigned long long)mb, b1 = (unsigned long long)(mb >> 64);
    u128 p00 = (u128)a0 * b0, p01 = (u128)a0 * b1;
    u128 p10 = (u128)a1 * b0, p11 = (u128)a1 * b1;
    unsigned long long w[4];
    u128 col = (unsigned long long)p00;
    w[0] = (unsigned long long)col; col >>= 64;
    col += (unsigned long long)(p00 >> 64) + (unsigned long long)p01
         + (unsigned long long)p10;
    w[1] = (unsigned long long)col; col >>= 64;
    col += (unsigned long long)(p01 >> 64) + (unsigned long long)(p10 >> 64)
         + (unsigned long long)p11;
    w[2] = (unsigned long long)col; col >>= 64;
    col += (unsigned long long)(p11 >> 64);
    w[3] = (unsigned long long)col;
    /* quotient magnitude = product >> 60, remainder = low 60 bits */
    unsigned long long q0 = (w[0] >> 60) | (w[1] << 4);
    unsigned long long q1 = (w[1] >> 60) | (w[2] << 4);
    unsigned long long q2 = (w[2] >> 60) | (w[3] << 4);
    unsigned long long q3 = w[3] >> 60;
    int rem = (w[0] & (((unsigned long long)1 << 60) - 1)) != 0;
    if (q2 != 0 || q3 != 0 || q1 >> 63) {
        fprintf(stderr, "mulS_round: rescaled product out of range\n");
        exit(1);
    }
    i128 q = (i128)(((u128)q1 << 64) | q0);
    if (!neg) return ceil_mode && rem ? q + 1 : q;
    return ceil_mode ? -q : (rem ? -q - 1 : -q);
}
static Iv iv_const(long n) { Iv r = { (i128)n * S, (i128)n * S }; return r; }
static Iv iv_add(Iv x, Iv y) { Iv r = { x.lo + y.lo, x.hi + y.hi }; return r; }
static Iv iv_sub(Iv x, Iv y) { Iv r = { x.lo - y.hi, x.hi - y.lo }; return r; }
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
static Iv iv_mul(Iv x, Iv y) {
    /* floor(min p / S) = min floor(p / S), ceil(max p / S) likewise */
    i128 xs[2] = { x.lo, x.hi }, ys[2] = { y.lo, y.hi };
    Iv r = { mulS_round(xs[0], ys[0], 0), mulS_round(xs[0], ys[0], 1) };
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < 2; j++) {
            i128 lo = mulS_round(xs[i], ys[j], 0);
            i128 hi = mulS_round(xs[i], ys[j], 1);
            if (lo < r.lo) r.lo = lo;
            if (hi > r.hi) r.hi = hi;
        }
    return r;
}
/* clamp to an upper-bound interval [0, max(0,hi)] */
static Iv iv_up(Iv x) { Iv r = { 0, x.hi > 0 ? x.hi : 0 }; return r; }

static long double iv_lo_ld(Iv x) { return (long double)x.lo / (long double)S; }
static long double iv_hi_ld(Iv x) { return (long double)x.hi / (long double)S; }
static void iv_print(const char *name, Iv x) {
    printf("%-28s [%.15Lf, %.15Lf]  width %.3Le\n", name,
           iv_lo_ld(x), iv_hi_ld(x), iv_hi_ld(x) - iv_lo_ld(x));
}
static void check(int ok, const char *what) {
    printf("%-52s %s\n", what, ok ? "OK" : "FAIL");
    if (!ok) exit(1);
}
/* exact floor/ceil sqrt for n <= 10^14 */
static long isqrt_floor(long long n) {
    long r = (long)sqrtl((long double)n);
    while ((i128)(r + 1) * (r + 1) <= n) r++;
    while ((i128)r * r > n) r--;
    return r;
}
static long isqrt_ceil(long long n) {
    long r = isqrt_floor(n);
    return (i128)r * r == n ? r : r + 1;
}
static int igcd(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }

static const int N = 2000000;
static const int SMAX = 200000;
static const int LMAX = 101;

static char *is_p;
static int *primes, nprimes;
static Iv *prime_u;      /* u_l for odd primes l, parallel to odd prime list */
static int *odd_primes, nodd;
static Iv u_small[256];  /* u_d for d <= 255 */
static Iv pref_small[256]; /* sum of u_d over odd d' <= d, d <= 255 */
static Iv a101, aN;

/* P_L = sum_{prime l >= L} u_l + tail, as interval */
static Iv tailP;
static Iv PL_bound(int L) {
    static Iv cache[102];
    static char done[102];
    if (L <= 101 && done[L]) return cache[L];
    Iv s = tailP;
    for (int i = 0; i < nodd; i++)
        if (odd_primes[i] >= L) s = iv_add(s, prime_u[i]);
    if (L <= 101) { cache[L] = s; done[L] = 1; }
    return s;
}

/* sup over r coprime to s, D > 100 of prime deficit, upper endpoint */
static i128 prime_deficit_sup_hi(int s, int L) {
    Iv *class_sum = calloc(s, sizeof(Iv));
    Iv total = { 0, 0 };
    i128 best = 0;
    /* min over coprime r of class_sum[r].lo, maintained incrementally */
    int argmin = 1;
    for (int r = 1; r < s; r++) if (igcd(r, s) == 1) { argmin = r; break; }
    if (s == 1) argmin = 0;
    for (int i = 0; i < nodd; i++) {
        int l = odd_primes[i];
        if (l < L) continue;
        total = iv_add(total, prime_u[i]);
        int r = l % s;
        class_sum[r] = iv_add(class_sum[r], prime_u[i]);
        if (r == argmin) {
            /* recompute min lo over coprime classes */
            i128 mn = -1; int am = argmin;
            for (int t = 0; t < s; t++) {
                if (igcd(t, s) != 1) continue;
                if (mn < 0 || class_sum[t].lo < mn) { mn = class_sum[t].lo; am = t; }
            }
            argmin = am;
        }
        if (l >= 100) {
            i128 val = ceildiv(total.hi, s) - class_sum[argmin].lo;
            if (val > best) best = val;
        }
    }
    /* D > N tail: deficit <= deficit(N) + tailP/s */
    i128 val = ceildiv(total.hi, s) - class_sum[argmin].lo + ceildiv(tailP.hi, s);
    if (val > best) best = val;
    free(class_sum);
    return best;
}

typedef struct { int s, L; Iv c; } Item;
static Item items[8192];
static int nitems;
/* Enumerate odd squarefree s <= SMAX with largest prime factor
   L <= LMAX (all prime factors <= LMAX), c = prod_{q|s} 1/(q-2).
   Same item set as mixed-sign-ec-bound.py. */
static void rec(int idx, int s, Iv c, int L) {
    if (s > 1) {
        items[nitems].s = s; items[nitems].L = L; items[nitems].c = c; nitems++;
    }
    for (int j = idx; j < nodd; j++) {
        int q = odd_primes[j];
        if (q > LMAX) break;
        if ((long)s * q > SMAX) break;
        rec(j + 1, s * q, iv_mulrat(c, 1, q - 2), q);
    }
}

int main(void) {
    is_p = malloc(N + 1);
    memset(is_p, 1, N + 1);
    is_p[0] = is_p[1] = 0;
    for (int i = 2; (long)i * i <= N; i++)
        if (is_p[i]) for (long j = (long)i * i; j <= N; j += i) is_p[j] = 0;
    primes = malloc((N / 10) * sizeof(int));
    for (int i = 2; i <= N; i++) if (is_p[i]) primes[nprimes++] = i;
    odd_primes = malloc(nprimes * sizeof(int));
    prime_u = malloc(nprimes * sizeof(Iv));
    for (int i = 0; i < nprimes; i++)
        if (primes[i] > 2) odd_primes[nodd++] = primes[i];

    /* a_d, H(d), u_d = 2 H(d) a_d / d as intervals, d = 1..N */
    Iv a = iv_const(1), H = iv_const(1);
    Iv pref = { 0, 0 };
    int pi = 0, oi = 0;
    for (int d = 1; d <= N; d++) {
        while (pi < nprimes && primes[pi] <= d) {
            int q = primes[pi++];
            a = iv_mulrat(a, q - 1, q);
            if (q > 2) {
                long t = (long)(q - 1) * (q - 1);
                H = iv_mulrat(H, t - 1, t);
            }
        }
        Iv u = iv_mulrat(iv_mul(H, a), 2, d);
        if (d < 256) u_small[d] = u;
        if (d & 1) pref = iv_add(pref, u);
        if (d < 256) pref_small[d] = pref;
        if (d == 101) a101 = a;
        if (d == N) aN = a;
        if (d > 2 && is_p[d]) prime_u[oi++] = u;
    }
    iv_print("a_2000000", aN);
    iv_print("a_101", a101);
    check(aN.hi * 1000 <= 39 * S, "a_N <= 0.039 (prime tail input)");
    /* sum_{prime l>N} u_l <= (3/2) a_N <= 0.0585 */
    tailP.lo = 0;
    tailP.hi = ceildiv(585 * S, 10000);

    /* enumerated s <= SMAX, L <= LMAX */
    rec(0, 1, iv_const(1), 1);
    printf("enumerated s: %d\n", nitems);
    check(nitems == 4564, "enumerated count matches float script (4564)");
    static i128 pd_cache[102];
    static char pd_done[102];
    Iv enum_bottom = { 0, 0 }, enum_prime = { 0, 0 };
    for (int i = 0; i < nitems; i++) {
        int s = items[i].s, L = items[i].L;
        int T = L;
        while (T % 2 == 0 || igcd(T, s) != 1) T++;
        Iv bottom = iv_sub(u_small[T],
                           iv_mulrat(iv_sub(pref_small[T], pref_small[L - 1]), 1, s));
        Iv pd;
        if (s <= LMAX) {
            if (!pd_done[s]) { pd_cache[s] = prime_deficit_sup_hi(s, L); pd_done[s] = 1; }
            pd.lo = 0; pd.hi = pd_cache[s];
        } else {
            pd = iv_up(iv_mulrat(PL_bound(L), 1, s));
        }
        enum_bottom = iv_add(enum_bottom, iv_mul(items[i].c, iv_up(bottom)));
        enum_prime = iv_add(enum_prime, iv_mul(items[i].c, pd));
    }
    iv_print("enumerated bottom", enum_bottom);
    iv_print("enumerated prime", enum_prime);
    Iv enumerated = iv_add(enum_bottom, enum_prime);
    iv_print("enumerated total", enumerated);

    /* tail s > SMAX, L <= LMAX, grouped by L */
    Iv tail_small = { 0, 0 };
    for (int li = 0; li < nodd && odd_primes[li] <= LMAX; li++) {
        int L = odd_primes[li];
        /* X^{-1/2} = sqrt(L/SMAX) <= ceil_sqrt(L*SMAX)/SMAX */
        Iv xinv = { 0, ceildiv(S * isqrt_ceil((long long)L * SMAX), SMAX) };
        Iv prod_sqrt = iv_const(1), prod_inv = iv_const(1);
        for (int j = 0; j < nodd && odd_primes[j] < L; j++) {
            int q = odd_primes[j];
            long cs = isqrt_ceil((long long)q * 1000000000000LL); /* >= 1e6 sqrt(q) */
            Iv f1 = { S, S + ceildiv(S * cs, 1000000L * (q - 2)) };
            prod_sqrt = iv_mul(prod_sqrt, f1);
            long fs = isqrt_floor((long long)q * 1000000000000LL); /* <= 1e6 sqrt(q) */
            Iv f2 = { S, S + ceildiv(S * 1000000L, (long)(q - 2) * fs) };
            prod_inv = iv_mul(prod_inv, f2);
        }
        Iv btail = iv_mul(iv_mul(iv_mulrat(u_small[L + 2], 1, L - 2), xinv), prod_sqrt);
        Iv ptail = iv_mul(iv_mul(iv_mulrat(PL_bound(L), 1, L * (L - 2)), xinv), prod_inv);
        tail_small = iv_add(tail_small, iv_add(iv_up(btail), iv_up(ptail)));
    }
    iv_print("tail s>SMAX, L<=101", tail_small);

    /* tail L > LMAX grouped: bottom 1.5*sum1, prime 3*a_101*sum2
       (a_{L-1} <= a_101 for L >= 102; no logarithm needed) */
    Iv sum1 = { 0, 0 }, sum2 = { 0, 0 };
    sum1 = iv_add(sum1, iv_mulrat(iv_const(1), 1, 400));
    sum1 = iv_add(sum1, iv_mulrat(iv_const(1), 1, 396));
    sum1 = iv_add(sum1, iv_mulrat(iv_const(1), 1, 404));
    sum1 = iv_add(sum1, iv_mulrat(iv_const(1), 1, 408));
    sum2 = iv_add(sum2, iv_mulrat(iv_const(1), 1, 200));
    sum2 = iv_add(sum2, iv_mulrat(iv_const(1), 1, 198));
    Iv tail_big = iv_add(iv_mulrat(sum1, 3, 2),
                         iv_mulrat(iv_mul(a101, sum2), 3, 1));
    iv_print("tail L>101 grouped", tail_big);

    Iv ec = iv_add(enumerated, iv_add(tail_small, tail_big));
    iv_print("E_C bound (D>100)", ec);
    check(ec.hi * 1000 <= 148 * S, "E_C <= 0.148");

    /* parity_C(99) and small-D crude core, interval replay of the
       exact-rational computation in mixed-sign-ec-bound.py */
    Iv par = { 0, 0 }, emax = { 0, 0 }, par99 = { 0, 0 };
    i128 small_max_hi = -4 * S;
    for (int D = 4; D <= 100; D++) {
        if (!is_p[D]) {
            Iv aD = iv_const(1), HD = iv_const(1);
            for (int i = 0; i < nprimes && primes[i] <= D; i++) {
                int q = primes[i];
                aD = iv_mulrat(aD, q - 1, q);
                if (q > 2) {
                    long t = (long)(q - 1) * (q - 1);
                    HD = iv_mulrat(HD, t - 1, t);
                }
            }
            Iv w = iv_mulrat(aD, 1, D);
            par = (D & 1) ? iv_add(par, w) : iv_sub(par, w);
            if (D & 1) {
                Iv corr = iv_const(1);
                for (int i = 0; i < nodd && odd_primes[i] <= D; i++) {
                    int q = odd_primes[i];
                    if (D % q != 0) corr = iv_mulrat(corr, q - 1, q - 2);
                }
                Iv term = iv_mul(w, iv_sub(iv_mulrat(iv_mul(HD, corr), 2, 1),
                                           iv_const(2)));
                emax = iv_add(emax, term);
            }
        }
        if (D == 99) par99 = par;
        if (D >= 6) {
            i128 hi = iv_add(par, emax).hi;
            if (hi > small_max_hi) small_max_hi = hi;
        }
    }
    iv_print("parity_C(99)", par99);
    printf("small-D crude core max hi (6<=D<=100): %.15Lf\n",
           (long double)small_max_hi / (long double)S);
    check(par99.hi * 1000 <= -247 * S, "parity_C(99) <= -0.247");
    check(small_max_hi * 100 <= -12 * S, "small-D crude core <= -0.12 (6<=D<=100)");
    check(12 * (par99.hi + ec.hi) <= -S,
          "parity_C(99) + E_C <= -1/12 (large-D core assembly)");
    printf("core bound numeric inputs interval-certified; "
           "D=4,5 exact -1/12 is in the Lean checker.\n");
    return 0;
}
