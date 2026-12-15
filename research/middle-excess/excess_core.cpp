// Erdős 460 primorial anchored-greedy excess core.
// Definitions (see README.md):
//   n = prod_{p<=Y} p, D = floor(sqrt(n-1)), offsets a=1..D.
//   a is rough iff gcd(a,n)=1.  Scanning a increasing, a rough offset is
//   selected iff no earlier selected mark n-c shares a prime factor with
//   n-a; equivalently no prime ell in (Y,D) with ell | n-a is already
//   active (owned by an earlier selected c with ell | n-c).
//   Rejected rough middle offsets d (Y<d<=D) get least blocking prime
//   assignment; active-prime assignment keeps every active prime that
//   blocks >=1 rejected rough middle offset.  Qualifying: p <= a*Y^2
//   (owner a>Y) and a qualifying use exists (the use that marked it).
// Output: one JSON object.  Scaled integer sums use SCALE=2^62 and
// floor(SCALE/x) terms, giving rigorous enclosures (see README).
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

static const unsigned long long SCALE = (1ULL << 62);

static std::string i128_to_string(__int128 x) {
    if (x == 0) return "0";
    bool neg = x < 0;
    if (neg) x = -x;
    std::string s;
    while (x > 0) {
        int digit = (int)(x % 10);
        s.push_back('0' + digit);
        x /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

static uint64_t isqrt_u128(unsigned __int128 x) {
    long double approx = sqrtl((long double)x);
    uint64_t r = (uint64_t)approx;
    while ((unsigned __int128)(r + 1) * (r + 1) <= x) ++r;
    while ((unsigned __int128)r * r > x) --r;
    return r;
}

struct TSpec {
    std::string name;
    __int128 t_low_scaled;   // <= T*SCALE
    __int128 t_high_scaled;  // >= T*SCALE
    long double t_ld;
};

struct OwnerAgg {
    uint32_t a;
    uint32_t k[2];              // 0=least, 1=active
    unsigned long long h_scaled[2];  // sum floor(SCALE/p)
    long double h[2];
    uint32_t min_p[2];
    long double max_delay[2];
};

struct TStats {
    __int128 excess_low_scaled = 0;   // sum of integer lower bounds for SCALE*excess_a
    __int128 excess_high_scaled = 0;  // sum of integer upper bounds
    long double excess_ld = 0;
    uint64_t contributors = 0;        // definite: H_low > T_high/a
    uint64_t ambiguous = 0;           // possible but not definite
    __int128 contrib_h_scaled = 0;
    __int128 contrib_inv_a_scaled = 0;  // sum floor(SCALE/a) over contributors
    uint64_t k_bucket_count[4] = {0, 0, 0, 0};       // k=1,2,3,>=4
    long double k_bucket_excess[4] = {0, 0, 0, 0};
    uint64_t class_count[3] = {0, 0, 0};  // pure delay k=1; pure mult k>=2,maxdelay<=1; mixed
    long double class_excess[3] = {0, 0, 0};
    uint64_t delay_bucket_primes[5] = {0, 0, 0, 0, 0};  // a/p <=.5,.5-1,1-2,2-4,>4 (contributors)
    long double delay_bucket_mass[5] = {0, 0, 0, 0, 0};
    long double delay_bucket_delay_sum[5] = {0, 0, 0, 0, 0};
};

static int delay_bucket(long double delay) {
    if (delay <= 0.5L) return 0;
    if (delay <= 1.0L) return 1;
    if (delay <= 2.0L) return 2;
    if (delay <= 4.0L) return 3;
    return 4;
}

int main(int argc, char** argv) {
    if (argc != 4) {
        std::fprintf(stderr, "usage: excess_core Y T_sqrtlog_low T_sqrtlog_high\n");
        return 2;
    }
    long Y = std::atol(argv[1]);
    if (Y < 2 || Y > 43) {
        std::fprintf(stderr, "Y out of supported range [2,43]\n");
        return 2;
    }
    long double t_sqrt_low = strtold(argv[2], nullptr);
    long double t_sqrt_high = strtold(argv[3], nullptr);

    // Primes up to Y first for n; D then determines full sieve.
    std::vector<uint32_t> small_primes;
    {
        std::vector<bool> comp(Y + 1, false);
        for (long i = 2; i <= Y; ++i) if (!comp[i]) {
            small_primes.push_back((uint32_t)i);
            if (i * i <= Y) for (long j = i * i; j <= Y; j += i) comp[j] = true;
        }
    }
    unsigned __int128 n128 = 1;
    for (uint32_t p : small_primes) n128 *= p;
    uint64_t n = (uint64_t)n128;  // 43# < 2^64
    uint64_t D = isqrt_u128(n128 - 1);
    if (D > 200000000ULL) {
        std::fprintf(stderr, "D too large\n");
        return 2;
    }

    // Sieve primes up to D.
    std::vector<uint32_t> primes;
    primes.reserve(7000000);
    {
        std::vector<uint8_t> comp(D + 1, 0);
        comp[0] = 1;
        if (D >= 1) comp[1] = 1;
        for (uint64_t i = 2; i * i <= D; ++i) if (!comp[i]) {
            for (uint64_t j = i * i; j <= D; j += i) comp[j] = 1;
        }
        for (uint64_t i = 2; i <= D; ++i) if (!comp[i]) primes.push_back((uint32_t)i);
    }

    // Rough offsets: gcd(a,n)=1.
    std::vector<uint8_t> rough(D + 1, 1);
    rough[0] = 0;
    for (uint32_t p : small_primes) {
        for (uint64_t a = p; a <= D; a += p) rough[a] = 0;
    }

    // Factor lists F(a) = {prime idx: Y<p<D, p | n-a} for rough a, CSR.
    std::vector<uint8_t> cnt(D + 1, 0);
    for (size_t idx = 0; idx < primes.size(); ++idx) {
        uint32_t p = primes[idx];
        if ((long)p <= Y) continue;
        if ((uint64_t)p >= D) break;
        uint64_t r = n % p;  // r != 0 since p > Y does not divide n
        for (uint64_t a = r; a <= D; a += p) {
            if (rough[a]) {
                if (cnt[a] == 255) { std::fprintf(stderr, "count overflow\n"); return 3; }
                cnt[a]++;
            }
        }
    }
    std::vector<uint32_t> offsets(D + 2, 0);
    uint64_t total_entries = 0;
    for (uint64_t a = 1; a <= D; ++a) {
        offsets[a] = (uint32_t)total_entries;
        total_entries += cnt[a];
        if (total_entries > 0xffffffffULL) { std::fprintf(stderr, "entries overflow\n"); return 3; }
    }
    offsets[D + 1] = (uint32_t)total_entries;
    cnt.clear(); cnt.shrink_to_fit();
    std::vector<uint32_t> entries((size_t)total_entries);
    {
        std::vector<uint32_t> cursor(offsets.begin(), offsets.begin() + (D + 1));
        for (size_t idx = 0; idx < primes.size(); ++idx) {
            uint32_t p = primes[idx];
            if ((long)p <= Y) continue;
            if ((uint64_t)p >= D) break;
            uint64_t r = n % p;
            for (uint64_t a = r; a <= D; a += p) {
                if (rough[a]) entries[cursor[a]++] = (uint32_t)idx;
            }
        }
    }

    // Greedy scan.
    std::vector<uint32_t> owner(primes.size(), 0);
    std::vector<uint8_t> least_used(primes.size(), 0);
    std::vector<uint8_t> active_used(primes.size(), 0);
    std::vector<uint32_t> least_first_d(primes.size(), 0);
    std::vector<uint32_t> active_first_d(primes.size(), 0);

    uint64_t rough_count = 0, rough_middle = 0;
    uint64_t selected_total = 0, selected_middle = 0, rejected_middle = 0;
    __int128 m_scaled = 0;             // sum floor(SCALE/a), middle selected
    __int128 total_sel_scaled = 0;     // all selected incl a=1
    for (uint64_t a = 1; a <= D; ++a) {
        if (!rough[a]) continue;
        ++rough_count;
        if ((long)a > Y) ++rough_middle;
        uint32_t begin = offsets[a], end = offsets[a + 1];
        bool blocked = false;
        uint32_t least_idx = 0;
        uint32_t least_p = UINT32_MAX;
        for (uint32_t e = begin; e < end; ++e) {
            uint32_t idx = entries[e];
            if (owner[idx] != 0) {
                blocked = true;
                if (primes[idx] < least_p) { least_p = primes[idx]; least_idx = idx; }
            }
        }
        if (!blocked) {
            ++selected_total;
            total_sel_scaled += (unsigned long long)(SCALE / a);
            if ((long)a > Y) {
                ++selected_middle;
                m_scaled += (unsigned long long)(SCALE / a);
            }
            for (uint32_t e = begin; e < end; ++e) {
                uint32_t idx = entries[e];
                if (owner[idx] != 0) { std::fprintf(stderr, "owner collision\n"); return 3; }
                owner[idx] = (uint32_t)a;
            }
        } else {
            if ((long)a > Y) {
                ++rejected_middle;
                if (!least_used[least_idx]) {
                    least_used[least_idx] = 1;
                    least_first_d[least_idx] = (uint32_t)a;
                }
                for (uint32_t e = begin; e < end; ++e) {
                    uint32_t idx = entries[e];
                    if (owner[idx] != 0 && !active_used[idx]) {
                        active_used[idx] = 1;
                        active_first_d[idx] = (uint32_t)a;
                    }
                }
            }
        }
    }
    // Free scan structures no longer needed.
    entries.clear(); entries.shrink_to_fit();
    offsets.clear(); offsets.shrink_to_fit();
    rough.clear(); rough.shrink_to_fit();

    // Prime-level category stats + records for middle-owner qualifying primes.
    struct Rec { uint32_t owner; uint32_t p; uint8_t flags; };  // bit0 least, bit1 active
    std::vector<Rec> recs;
    recs.reserve(4000000);

    // categories: 0 inactive, 1 owner=1, 2 middle owner; used: 0 least,1 active,2 any-active-owner (activated)
    uint64_t cat_count[3] = {0, 0, 0};
    __int128 cat_mass_scaled[3] = {0, 0, 0};
    uint64_t used_count[3][2] = {};
    __int128 used_mass_scaled[3][2] = {};
    uint64_t qual_count[3][2] = {};       // used and p <= owner*Y^2 (owner>=1)
    __int128 qual_mass_scaled[3][2] = {};
    uint64_t nonqual_used_middle_count[2] = {0, 0};
    __int128 nonqual_used_middle_mass[2] = {0, 0};
    long double max_first_use_log_ratio[2] = {0, 0};  // log d / (((log2 log2 p)^4) log p), first use
    uint64_t first_use_checked[2] = {0, 0};

    uint64_t Y2 = (uint64_t)Y * (uint64_t)Y;
    for (size_t idx = 0; idx < primes.size(); ++idx) {
        uint32_t p = primes[idx];
        if ((long)p <= Y || (uint64_t)p >= D) continue;
        uint32_t ow = owner[idx];
        int cat = (ow == 0 ? 0 : (ow == 1 ? 1 : 2));
        cat_count[cat]++;
        cat_mass_scaled[cat] += (unsigned long long)(SCALE / p);
        bool used[2] = {least_used[idx] != 0, active_used[idx] != 0};
        uint32_t first_d[2] = {least_first_d[idx], active_first_d[idx]};
        for (int u = 0; u < 2; ++u) if (used[u]) {
            used_count[cat][u]++;
            used_mass_scaled[cat][u] += (unsigned long long)(SCALE / p);
            if (ow >= 1 && (uint64_t)p <= (uint64_t)ow * Y2) {
                qual_count[cat][u]++;
                qual_mass_scaled[cat][u] += (unsigned long long)(SCALE / p);
            } else if (cat == 2) {
                nonqual_used_middle_count[u]++;
                nonqual_used_middle_mass[u] += (unsigned long long)(SCALE / p);
            }
            if (first_d[u] > 0 && p > 4) {
                long double l2l2 = log2l(log2l((long double)p));
                if (l2l2 > 0) {
                    long double ratio = logl((long double)first_d[u]) /
                                        (powl(l2l2, 4.0L) * logl((long double)p));
                    if (ratio > max_first_use_log_ratio[u]) max_first_use_log_ratio[u] = ratio;
                    first_use_checked[u]++;
                }
            }
        }
        if (cat == 2 && (used[0] || used[1]) && (uint64_t)p <= (uint64_t)ow * Y2) {
            uint8_t flags = (used[0] ? 1 : 0) | (used[1] ? 2 : 0);
            recs.push_back({ow, p, flags});
        }
    }

    std::sort(recs.begin(), recs.end(), [](const Rec& x, const Rec& y) {
        if (x.owner != y.owner) return x.owner < y.owner;
        return x.p < y.p;
    });

    std::vector<TSpec> tspecs;
    {
        TSpec t;
        t.name = "sqrt_log_Y";
        t.t_ld = (t_sqrt_low + t_sqrt_high) / 2;
        // +-16 scaled units of slack for long-double parsing/rounding.
        t.t_low_scaled = (__int128)floorl(t_sqrt_low * (long double)SCALE) - 16;
        t.t_high_scaled = (__int128)ceill(t_sqrt_high * (long double)SCALE) + 16;
        tspecs.push_back(t);
        for (long tv : {1L, 2L, 4L}) {
            TSpec s;
            s.name = std::to_string(tv);
            s.t_ld = tv;
            s.t_low_scaled = (__int128)tv * SCALE;
            s.t_high_scaled = (__int128)tv * SCALE;
            tspecs.push_back(s);
        }
    }

    // Aggregate owners; T stats per assignment.
    std::vector<OwnerAgg> aggs;
    aggs.reserve(recs.size() / 2 + 1);
    TStats tstats[2][4];
    uint64_t owners_with_h[2] = {0, 0};
    uint64_t k_dist_count[2][4] = {};
    long double k_dist_mass[2][4] = {};
    uint64_t all_delay_bucket_primes[2][5] = {};
    long double all_delay_bucket_mass[2][5] = {};
    std::vector<long double> ah_values[2];

    size_t i = 0;
    while (i < recs.size()) {
        size_t j = i;
        while (j < recs.size() && recs[j].owner == recs[i].owner) ++j;
        OwnerAgg agg{};
        agg.a = recs[i].owner;
        agg.k[0] = agg.k[1] = 0;
        agg.h_scaled[0] = agg.h_scaled[1] = 0;
        agg.h[0] = agg.h[1] = 0;
        agg.min_p[0] = agg.min_p[1] = UINT32_MAX;
        agg.max_delay[0] = agg.max_delay[1] = 0;
        for (size_t e = i; e < j; ++e) {
            uint32_t p = recs[e].p;
            long double delay = (long double)agg.a / (long double)p;
            for (int u = 0; u < 2; ++u) if (recs[e].flags & (u == 0 ? 1 : 2)) {
                agg.k[u]++;
                agg.h_scaled[u] += (unsigned long long)(SCALE / p);
                agg.h[u] += 1.0L / (long double)p;
                if (p < agg.min_p[u]) agg.min_p[u] = p;
                if (delay > agg.max_delay[u]) agg.max_delay[u] = delay;
                int db = delay_bucket(delay);
                all_delay_bucket_primes[u][db]++;
                all_delay_bucket_mass[u][db] += 1.0L / (long double)p;
            }
        }
        for (int u = 0; u < 2; ++u) {
            if (agg.k[u] == 0) continue;
            owners_with_h[u]++;
            int kb = agg.k[u] >= 4 ? 3 : (int)agg.k[u] - 1;
            k_dist_count[u][kb]++;
            k_dist_mass[u][kb] += agg.h[u];
            ah_values[u].push_back((long double)agg.a * agg.h[u]);
            for (int ti = 0; ti < 4; ++ti) {
                const TSpec& ts = tspecs[ti];
                TStats& st = tstats[u][ti];
                // H in [h_scaled/SCALE, (h_scaled+k)/SCALE]
                __int128 h_low = (__int128)agg.h_scaled[u];
                __int128 h_high = h_low + agg.k[u];
                // definite contributor: h_low/SCALE > t_high/a  <=> a*h_low > t_high*? 
                // careful: h_low is already SCALE*H_low, t_high_scaled is SCALE*T_high.
                // H_low > T_high/a <=> h_low/SCALE > t_high_scaled/(SCALE*a) <=> a*h_low > t_high_scaled.
                bool definite = (__int128)agg.a * h_low > ts.t_high_scaled;
                bool possible = (__int128)agg.a * h_high > ts.t_low_scaled;
                if (definite) st.contributors++;
                else if (possible) st.ambiguous++;
                // Integer bounds for SCALE*max(H - T/a, 0):
                // low  = max(h_low  - ceil(t_high_scaled/a), 0)
                // high = max(h_high - floor(t_low_scaled/a), 0)
                __int128 ceil_div = (ts.t_high_scaled + agg.a - 1) / agg.a;
                __int128 floor_div = ts.t_low_scaled / agg.a;
                __int128 low_term = h_low - ceil_div;
                __int128 high_term = h_high - floor_div;
                if (low_term > 0) st.excess_low_scaled += low_term;
                if (high_term > 0) st.excess_high_scaled += high_term;
                long double excess_ld = agg.h[u] - ts.t_ld / (long double)agg.a;
                if (excess_ld > 0) {
                    st.excess_ld += excess_ld;
                    if (definite) {
                        st.contrib_h_scaled += h_low;
                        st.contrib_inv_a_scaled += (unsigned long long)(SCALE / agg.a);
                    }
                    int kbb = agg.k[u] >= 4 ? 3 : (int)agg.k[u] - 1;
                    st.k_bucket_count[kbb]++;
                    st.k_bucket_excess[kbb] += excess_ld;
                    int cls = (agg.k[u] == 1) ? 0 : (agg.max_delay[u] <= 1.0L ? 1 : 2);
                    st.class_count[cls]++;
                    st.class_excess[cls] += excess_ld;
                    for (size_t e = i; e < j; ++e) {
                        if (!(recs[e].flags & (u == 0 ? 1 : 2))) continue;
                        long double delay = (long double)agg.a / (long double)recs[e].p;
                        int db = delay_bucket(delay);
                        st.delay_bucket_primes[db]++;
                        st.delay_bucket_mass[db] += 1.0L / (long double)recs[e].p;
                        st.delay_bucket_delay_sum[db] += delay;
                    }
                }
            }
        }
        aggs.push_back(agg);
        i = j;
    }

    // Quantiles of aH among owners with H>0; top owners per assignment.
    auto quantile = [](std::vector<long double>& v, long double q) -> long double {
        if (v.empty()) return 0;
        std::sort(v.begin(), v.end());
        size_t idx = (size_t)floorl(q * (long double)(v.size() - 1));
        return v[idx];
    };
    long double ah_quant[2][5];
    long double ah_max[2] = {0, 0};
    for (int u = 0; u < 2; ++u) {
        long double qs[5] = {0.5L, 0.9L, 0.99L, 0.999L, 1.0L};
        for (int qi = 0; qi < 5; ++qi) ah_quant[u][qi] = quantile(ah_values[u], qs[qi]);
        ah_max[u] = ah_quant[u][4];
    }

    struct TopEntry { uint32_t a; uint32_t k; long double h; long double ah; uint32_t min_p; long double max_delay; std::vector<uint32_t> primes_list; };
    std::vector<TopEntry> tops[2];
    for (int u = 0; u < 2; ++u) {
        std::vector<size_t> idxs;
        idxs.reserve(aggs.size());
        for (size_t e = 0; e < aggs.size(); ++e) if (aggs[e].k[u] > 0) idxs.push_back(e);
        size_t take = std::min<size_t>(idxs.size(), 20);
        std::partial_sort(idxs.begin(), idxs.begin() + take, idxs.end(), [&](size_t x, size_t y) {
            return (long double)aggs[x].a * aggs[x].h[u] > (long double)aggs[y].a * aggs[y].h[u];
        });
        std::unordered_set<uint32_t> want;
        for (size_t t = 0; t < take; ++t) {
            const OwnerAgg& agg = aggs[idxs[t]];
            TopEntry te;
            te.a = agg.a; te.k = agg.k[u]; te.h = agg.h[u];
            te.ah = (long double)agg.a * agg.h[u];
            te.min_p = agg.min_p[u]; te.max_delay = agg.max_delay[u];
            tops[u].push_back(te);
            want.insert(agg.a);
        }
        // Attach prime lists by scanning records once.
        std::unordered_set<uint32_t> seen;
        for (const Rec& r : recs) {
            if (want.count(r.owner) && (r.flags & (u == 0 ? 1 : 2))) {
                for (auto& te : tops[u]) if (te.a == r.owner) te.primes_list.push_back(r.p);
            }
        }
        (void)seen;
    }

    // JSON output.
    std::cout << std::setprecision(18) << std::fixed;
    auto ld = [](long double x) {
        std::ostringstream oss;
        oss << std::setprecision(18) << std::fixed << (double)x;
        // Print long double with more digits via snprintf.
        char buf[128];
        std::snprintf(buf, sizeof(buf), "%.18Lf", x);
        return std::string(buf);
    };
    std::cout << "{\n";
    std::cout << "\"Y\": " << Y << ", \"n\": \"" << n << "\", \"D\": " << D << ",\n";
    std::cout << "\"scale\": \"" << SCALE << "\",\n";
    std::cout << "\"rough_count\": " << rough_count << ", \"rough_middle\": " << rough_middle << ",\n";
    std::cout << "\"selected_total\": " << selected_total << ", \"selected_middle\": " << selected_middle
              << ", \"rejected_middle\": " << rejected_middle << ",\n";
    std::cout << "\"m_scaled_low\": \"" << i128_to_string(m_scaled) << "\",\n";
    std::cout << "\"total_selected_scaled_low\": \"" << i128_to_string(total_sel_scaled) << "\",\n";
    std::cout << "\"total_entries\": " << total_entries << ",\n";
    const char* cat_names[3] = {"inactive", "owner1", "middle"};
    std::cout << "\"prime_categories\": {";
    for (int c = 0; c < 3; ++c) {
        if (c) std::cout << ", ";
        std::cout << "\"" << cat_names[c] << "\": {\"count\": " << cat_count[c]
                  << ", \"mass_scaled_low\": \"" << i128_to_string(cat_mass_scaled[c]) << "\"}";
    }
    std::cout << "},\n";
    const char* assign_names[2] = {"least", "active"};
    std::cout << "\"assignments\": {\n";
    for (int u = 0; u < 2; ++u) {
        if (u) std::cout << ",\n";
        std::cout << "\"" << assign_names[u] << "\": {\n";
        std::cout << "\"used_by_category\": {";
        for (int c = 0; c < 3; ++c) {
            if (c) std::cout << ", ";
            std::cout << "\"" << cat_names[c] << "\": {\"count\": " << used_count[c][u]
                      << ", \"mass_scaled_low\": \"" << i128_to_string(used_mass_scaled[c][u])
                      << "\", \"qual_count\": " << qual_count[c][u]
                      << ", \"qual_mass_scaled_low\": \"" << i128_to_string(qual_mass_scaled[c][u]) << "\"}";
        }
        std::cout << "},\n";
        std::cout << "\"nonqual_used_middle_count\": " << nonqual_used_middle_count[u]
                  << ", \"nonqual_used_middle_mass_scaled_low\": \"" << i128_to_string(nonqual_used_middle_mass[u]) << "\",\n";
        std::cout << "\"max_first_use_log_ratio\": " << ld(max_first_use_log_ratio[u])
                  << ", \"first_use_checked\": " << first_use_checked[u] << ",\n";
        std::cout << "\"owners_with_h\": " << owners_with_h[u] << ",\n";
        std::cout << "\"ah_max\": " << ld(ah_max[u]) << ", \"ah_quantiles_hpos\": [";
        for (int qi = 0; qi < 5; ++qi) { if (qi) std::cout << ", "; std::cout << ld(ah_quant[u][qi]); }
        std::cout << "],\n";
        std::cout << "\"k_distribution\": [";
        for (int b = 0; b < 4; ++b) {
            if (b) std::cout << ", ";
            std::cout << "{\"owners\": " << k_dist_count[u][b] << ", \"mass\": " << ld(k_dist_mass[u][b]) << "}";
        }
        std::cout << "],\n";
        std::cout << "\"all_delay_buckets\": [";
        for (int b = 0; b < 5; ++b) {
            if (b) std::cout << ", ";
            std::cout << "{\"primes\": " << all_delay_bucket_primes[u][b] << ", \"mass\": " << ld(all_delay_bucket_mass[u][b]) << "}";
        }
        std::cout << "],\n";
        std::cout << "\"excess\": {\n";
        for (int ti = 0; ti < 4; ++ti) {
            if (ti) std::cout << ",\n";
            const TStats& st = tstats[u][ti];
            std::cout << "\"" << tspecs[ti].name << "\": {";
            std::cout << "\"T\": " << ld(tspecs[ti].t_ld);
            std::cout << ", \"excess_low_scaled\": \"" << i128_to_string(st.excess_low_scaled) << "\"";
            std::cout << ", \"excess_high_scaled\": \"" << i128_to_string(st.excess_high_scaled) << "\"";
            std::cout << ", \"excess_ld\": " << ld(st.excess_ld);
            std::cout << ", \"contributors\": " << st.contributors;
            std::cout << ", \"ambiguous\": " << st.ambiguous;
            std::cout << ", \"contrib_h_scaled_low\": \"" << i128_to_string(st.contrib_h_scaled) << "\"";
            std::cout << ", \"contrib_inv_a_scaled_low\": \"" << i128_to_string(st.contrib_inv_a_scaled) << "\"";
            std::cout << ", \"k_buckets\": [";
            for (int b = 0; b < 4; ++b) {
                if (b) std::cout << ", ";
                std::cout << "{\"owners\": " << st.k_bucket_count[b] << ", \"excess\": " << ld(st.k_bucket_excess[b]) << "}";
            }
            std::cout << "], \"classes\": [";
            for (int b = 0; b < 3; ++b) {
                if (b) std::cout << ", ";
                std::cout << "{\"owners\": " << st.class_count[b] << ", \"excess\": " << ld(st.class_excess[b]) << "}";
            }
            std::cout << "], \"contributor_delay_buckets\": [";
            for (int b = 0; b < 5; ++b) {
                if (b) std::cout << ", ";
                std::cout << "{\"primes\": " << st.delay_bucket_primes[b]
                          << ", \"mass\": " << ld(st.delay_bucket_mass[b])
                          << ", \"delay_sum\": " << ld(st.delay_bucket_delay_sum[b]) << "}";
            }
            std::cout << "]}";
        }
        std::cout << "\n},\n";
        std::cout << "\"top_owners\": [";
        for (size_t t = 0; t < tops[u].size(); ++t) {
            if (t) std::cout << ", ";
            const TopEntry& te = tops[u][t];
            std::cout << "{\"a\": " << te.a << ", \"k\": " << te.k << ", \"h\": " << ld(te.h)
                      << ", \"ah\": " << ld(te.ah) << ", \"min_p\": " << te.min_p
                      << ", \"max_delay\": " << ld(te.max_delay) << ", \"primes\": [";
            for (size_t e = 0; e < te.primes_list.size(); ++e) {
                if (e) std::cout << ", ";
                std::cout << te.primes_list[e];
            }
            std::cout << "]}";
        }
        std::cout << "]\n}";
    }
    std::cout << "\n}\n}\n";
    return 0;
}
