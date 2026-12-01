// Exhaustive scan of all 2^k class-constant binary words on an orbit scheme (Gray code).
// Input (stdin): k nz  sizes[k]  zero_class  nz class ids[nz]  N[k][k][k] (N[kk][c][d])
//   then nA, then for each h in {2,4,8,16}: count, followed by vectors (nz values, mod 256) of
//   A = (h-1)P_V + P_Z - (A at first nz)   [difference vectors], each with its base value.
// Output lines:
//   C j c r mask           : P_W == c (mod 2^j) on all nonzero classes (j = 7..4), r = sum mod 256
//   G2 r c mask1 mask2     : P_W1 + P_W2 == c (mod 256) on all nonzero classes, common r (k <= 24)
//   D h c mask aidx        : h P_W + A == c (mod 256)
#include <cstdio>
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
#include <map>
#include <set>
#include <unordered_map>
using namespace std;
typedef long long ll;
int main(int argc, char** argv) {
    int k, nz; cin >> k >> nz;
    vector<ll> sz(k); for (auto& x : sz) cin >> x;
    int zc; cin >> zc;
    vector<int> cls(nz); for (auto& x : cls) cin >> x;
    vector<ll> N((size_t)k * k * k); for (auto& x : N) cin >> x;
    auto n_ = [&](int kk, int c, int d) { return N[((size_t)kk * k + c) * k + d]; };
    // A tables
    map<int, unordered_map<string, pair<int,int>>> Atab;  // h -> diffvec -> (base, idx)
    for (int h : {2, 4, 8, 16}) {
        int cnt; cin >> cnt;
        for (int i = 0; i < cnt; i++) {
            int base; cin >> base; string key(nz, 0);
            for (int j = 0; j < nz; j++) { int v; cin >> v; key[j] = (char)(unsigned char)v; }
            Atab[h].emplace(key, make_pair(base, i));
        }
    }
    bool do_g2 = k <= 24;
    // state: w[c] = +-1, S[kk][c] = sum_d (N[kk][c][d] + N[kk][d][c]) w_d ; P[kk] = sum_cd N w_c w_d
    vector<int> w(k, 1);
    vector<ll> P(nz, 0), S((size_t)nz * k, 0);
    ll r = 0; for (int c = 0; c < k; c++) r += sz[c];
    for (int a = 0; a < nz; a++) {
        int kk = cls[a];
        for (int c = 0; c < k; c++) for (int d = 0; d < k; d++) P[a] += n_(kk, c, d);
        for (int c = 0; c < k; c++) { ll s = 0; for (int d = 0; d < k; d++) s += n_(kk, c, d) + n_(kk, d, c); S[(size_t)a * k + c] = s; }
    }
    unordered_map<string, vector<unsigned>> g2[2];
    uint64_t total = 1ull << k;
    vector<string> keys; // not stored
    auto emit = [&](uint64_t mask) {
        int rr = ((r % 256) + 256) % 256;
        // C records
        for (int j = 7; j >= 4; j--) {
            ll m = 1ll << j; ll c0 = ((P[0] % m) + m) % m; bool ok = true;
            for (int a = 1; a < nz && ok; a++) if ((((P[a] % m) + m) % m) != c0) ok = false;
            if (ok) { printf("C %d %lld %d %llu\n", j, c0, rr, (unsigned long long)mask); break; }
        }
        if (rr == 1 || rr == 129) {
            for (int h : {2, 4, 8, 16}) {
                auto& T = Atab[h]; if (T.empty()) continue;
                string key(nz, 0); ll b0 = ((h * P[0]) % 256 + 256) % 256;
                for (int a = 0; a < nz; a++) { ll v = ((h * P[a]) % 256 + 256) % 256; key[a] = (char)(unsigned char)(((-(v - b0)) % 256 + 256) % 256); }
                auto it = T.find(key);
                if (it != T.end()) printf("D %d %lld %llu %d\n", h, (b0 + it->second.first) % 256, (unsigned long long)mask, it->second.second);
            }
            if (do_g2) {
                string key(nz, 0), neg(nz, 0); ll b0 = ((P[0] % 256) + 256) % 256;
                for (int a = 0; a < nz; a++) { ll v = ((P[a] % 256) + 256) % 256; key[a] = (char)(unsigned char)((v - b0 + 256) % 256); neg[a] = (char)(unsigned char)((256 - (v - b0 + 256) % 256) % 256); }
                int ri = rr == 1 ? 0 : 1;
                auto it = g2[ri].find(neg);
                if (it != g2[ri].end()) {
                    // report one partner per distinct c (c depends on partner base)
                    set<int> seen;
                    for (unsigned m2 : it->second) {
                        // recompute partner base: store base in high bits
                        int pb = m2 >> 24; unsigned mm = m2 & 0xFFFFFF;
                        int c = (b0 + pb) % 256;
                        if (seen.insert(c).second) printf("G2 %d %d %llu %u\n", rr, c, (unsigned long long)mask, mm);
                        if (seen.size() > 8) break;
                    }
                }
                auto& v = g2[ri][key]; if (v.size() < 16) v.push_back(((unsigned)b0 << 24) | (unsigned)mask);
            }
        }
    };
    emit(0);
    for (uint64_t i = 1; i < total; i++) {
        int c = __builtin_ctzll(i);
        uint64_t gray = i ^ (i >> 1);
        // flip c: w_c -> -w_c
        int wc = w[c];
        for (int a = 0; a < nz; a++) {
            ll s = S[(size_t)a * k + c] - 2 * n_(cls[a], c, c) * wc; // exclude d=c terms (counted twice)
            P[a] += -2 * wc * s;  // terms with exactly one index c flip sign; diagonal unchanged
        }
        w[c] = -wc; r += -2 * wc * sz[c];
        for (int a = 0; a < nz; a++) {
            int kk = cls[a];
            for (int e = 0; e < k; e++) S[(size_t)a * k + e] += -2 * wc * (n_(kk, e, c) + n_(kk, c, e));
        }
        emit(gray);
    }
    return 0;
}
