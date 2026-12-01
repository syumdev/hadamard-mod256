// mhcheck: verify that a +-1 matrix H satisfies H H^T == n I (mod M) for arbitrary moduli M.
// C++20, standard library only. Multithreaded with std::thread.
//
// Usage: mhcheck FILE [-m M]... [--rows-only] [--max-report K] [--threads T] [--hist] [--json OUT]
//   M >= 1 checks the congruence mod M; M = 0 checks the exact identity H H^T = n I.
//   With no -m, the tool still reports the gcd of all off-diagonal inner products, which
//   decides every modulus at once: H passes mod M iff M divides gcd (gcd 0 = exact Hadamard).
//
// Input formats (detected from content, not extension):
//   .npy  NumPy v1/v2/v3 header, integer dtype i1/i2/i4/i8/u1 (any endianness), C or Fortran order.
//   text  one row per non-empty line; '#' starts a comment. A row is either a string of
//         '+'/'-' characters, or integers separated by whitespace/commas (e.g. "1 -1 1").
//
// Checks: square, every entry exactly +1 or -1, then all pairs i<j of rows (H H^T) and,
// unless --rows-only, of columns (H^T H). The diagonal equals n identically.
// Inner product of packed rows = n - 2*popcount(x ^ y); all counters are 64-bit.
// Exit status: 0 = every requested check passes, 1 = some congruence fails, 2 = malformed input.
#include <algorithm>
#include <atomic>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

struct Malformed { std::string msg; };
[[noreturn]] static void bad(const std::string& m) { throw Malformed{m}; }

// ---------------------------------------------------------------- input

static std::vector<std::vector<int64_t>> read_npy(const std::vector<unsigned char>& b) {
    if (b.size() < 10) bad("truncated npy");
    unsigned major = b[6];
    size_t hlen, off;
    if (major == 1) { hlen = b[8] | (size_t(b[9]) << 8); off = 10; }
    else if (major == 2 || major == 3) {
        if (b.size() < 12) bad("truncated npy");
        hlen = b[8] | (size_t(b[9]) << 8) | (size_t(b[10]) << 16) | (size_t(b[11]) << 24); off = 12;
    } else bad("unsupported npy version");
    if (off + hlen > b.size()) bad("truncated npy header");
    std::string h(b.begin() + off, b.begin() + off + hlen);
    auto field = [&](const std::string& key) {
        size_t p = h.find("'" + key + "'");
        if (p == std::string::npos) bad("npy header lacks " + key);
        p = h.find(':', p);
        return p + 1;
    };
    size_t p = field("descr");
    size_t q1 = h.find('\'', p), q2 = h.find('\'', q1 + 1);
    std::string descr = h.substr(q1 + 1, q2 - q1 - 1);
    p = field("fortran_order");
    while (h[p] == ' ') ++p;
    bool fortran = h.compare(p, 4, "True") == 0;
    p = field("shape");
    size_t l = h.find('(', p), r = h.find(')', l);
    std::vector<size_t> shape;
    std::stringstream ss(h.substr(l + 1, r - l - 1));
    std::string tok;
    while (std::getline(ss, tok, ',')) {
        tok.erase(std::remove(tok.begin(), tok.end(), ' '), tok.end());
        if (!tok.empty()) shape.push_back(std::stoull(tok));
    }
    if (shape.size() != 2) bad("npy array is not 2-dimensional");
    if (descr.size() < 3) bad("bad dtype " + descr);
    char endian = descr[0], kind = descr[1];
    int width = std::stoi(descr.substr(2));
    if (!((kind == 'i' && (width == 1 || width == 2 || width == 4 || width == 8)) || (kind == 'u' && width == 1)))
        bad("unsupported dtype " + descr + " (need integer i1/i2/i4/i8/u1)");
    bool big = endian == '>';
    size_t rows = shape[0], cols = shape[1], data = off + hlen;
    if (b.size() != data + rows * cols * width) bad("npy data size mismatch");
    std::vector<std::vector<int64_t>> M(rows, std::vector<int64_t>(cols));
    for (size_t k = 0; k < rows * cols; ++k) {
        const unsigned char* e = &b[data + k * width];
        uint64_t u = 0;
        for (int t = 0; t < width; ++t) u |= uint64_t(e[big ? width - 1 - t : t]) << (8 * t);
        int64_t v;
        if (kind == 'u') v = int64_t(u);
        else if (width == 8) v = int64_t(u);
        else { uint64_t sign = uint64_t(1) << (8 * width - 1); v = int64_t(u ^ sign) - int64_t(sign); }
        size_t i = fortran ? k % rows : k / cols, j = fortran ? k / rows : k % cols;
        M[i][j] = v;
    }
    return M;
}

static std::vector<std::vector<int64_t>> read_text(const std::string& s) {
    std::vector<std::vector<int64_t>> M;
    std::stringstream in(s);
    std::string line;
    size_t lineno = 0;
    while (std::getline(in, line)) {
        ++lineno;
        size_t c = line.find('#');
        if (c != std::string::npos) line.resize(c);
        for (char& ch : line) if (ch == ',' || ch == '\t' || ch == '\r') ch = ' ';
        size_t a = line.find_first_not_of(' ');
        if (a == std::string::npos) continue;
        line = line.substr(a, line.find_last_not_of(' ') - a + 1);
        std::vector<int64_t> row;
        if (line.find_first_not_of("+-") == std::string::npos && line.find(' ') == std::string::npos) {
            for (char ch : line) row.push_back(ch == '+' ? 1 : -1);
        } else {
            std::stringstream ls(line);
            std::string t;
            while (ls >> t) {
                if (t == "+") { row.push_back(1); continue; }
                if (t == "-") { row.push_back(-1); continue; }
                char* end = nullptr;
                long long v = std::strtoll(t.c_str(), &end, 10);
                if (*end != '\0') bad("line " + std::to_string(lineno) + ": bad token '" + t + "'");
                row.push_back(v);
            }
        }
        M.push_back(std::move(row));
    }
    return M;
}

// Raw packed rows (--packed N): n rows of ceil(n/8) bytes; bit j%8 (LSB first) of byte j/8 of row i
// is 1 iff H[i][j] == -1. Every entry is +-1 by construction, so the checks are on the encoding:
// exact file size, and zero padding bits after column n-1 in each row.
static std::vector<uint64_t> read_packed(const std::string& path, size_t n) {
    std::ifstream f(path, std::ios::binary);
    if (!f) bad("cannot open " + path);
    size_t stride = (n + 63) / 64, bytes = (n + 7) / 8;
    std::vector<uint64_t> W(n * stride, 0);
    std::vector<unsigned char> buf(bytes);
    for (size_t i = 0; i < n; ++i) {
        if (!f.read(reinterpret_cast<char*>(buf.data()), std::streamsize(bytes)))
            bad("packed file too short: row " + std::to_string(i) + " incomplete (expected " +
                std::to_string(n * bytes) + " bytes)");
        if (n % 8 && (buf[bytes - 1] >> (n % 8)))
            bad("nonzero padding bits in packed row " + std::to_string(i));
        for (size_t j = 0; j < bytes; ++j) W[i * stride + j / 8] |= uint64_t(buf[j]) << (8 * (j % 8));
    }
    if (f.peek() != std::ifstream::traits_type::eof())
        bad("packed file too long: extra bytes after " + std::to_string(n * bytes));
    return W;
}

static std::vector<uint64_t> transpose_packed(const std::vector<uint64_t>& W, size_t n, size_t stride) {
    std::vector<uint64_t> WT(n * stride, 0);
    for (size_t i = 0; i < n; ++i)
        for (size_t w = 0; w < stride; ++w) {
            uint64_t v = W[i * stride + w];
            while (v) {
                size_t j = w * 64 + size_t(std::countr_zero(v));
                WT[j * stride + i / 64] |= uint64_t(1) << (i % 64);
                v &= v - 1;
            }
        }
    return WT;
}

// ---------------------------------------------------------------- core

struct Fail { size_t i, j; int64_t ip; };
struct ModStat { int64_t M; uint64_t fails = 0; std::vector<Fail> first; };
struct Side {
    uint64_t pairs = 0;
    int64_t gcd = 0;  // gcd of |inner products| over i<j; 0 iff all vanish
    std::vector<uint64_t> hist;  // hist[(ip + n) / 2] (ip has the parity of n)
    std::vector<ModStat> mods;
};

static Side check_side(const std::vector<uint64_t>& W, size_t n, size_t stride, const std::vector<int64_t>& Ms,
                       size_t maxrep, unsigned T) {
    std::atomic<size_t> next{0};
    std::vector<Side> part(T);
    auto work = [&](unsigned t) {
        Side& s = part[t];
        s.hist.assign(n + 1, 0);
        for (int64_t M : Ms) s.mods.push_back(ModStat{M, 0, {}});
        for (;;) {
            size_t i = next.fetch_add(1);
            if (i >= n) break;
            const uint64_t* a = &W[i * stride];
            for (size_t j = i + 1; j < n; ++j) {
                const uint64_t* b = &W[j * stride];
                uint64_t d = 0;
                for (size_t k = 0; k < stride; ++k) d += uint64_t(std::popcount(a[k] ^ b[k]));
                int64_t ip = int64_t(n) - 2 * int64_t(d);
                s.pairs++;
                s.hist[(ip + int64_t(n)) / 2]++;
                s.gcd = std::gcd(s.gcd, ip < 0 ? -ip : ip);
                for (auto& m : s.mods) {
                    bool ok = m.M == 0 ? ip == 0 : ip % m.M == 0;
                    if (!ok) { m.fails++; if (m.first.size() < maxrep) m.first.push_back({i, j, ip}); }
                }
            }
        }
    };
    std::vector<std::thread> th;
    for (unsigned t = 0; t < T; ++t) th.emplace_back(work, t);
    for (auto& x : th) x.join();
    Side r;
    r.hist.assign(n + 1, 0);
    for (int64_t M : Ms) r.mods.push_back(ModStat{M, 0, {}});
    for (auto& s : part) {
        r.pairs += s.pairs;
        r.gcd = std::gcd(r.gcd, s.gcd);
        for (size_t k = 0; k <= n; ++k) r.hist[k] += s.hist[k];
        for (size_t q = 0; q < Ms.size(); ++q) {
            r.mods[q].fails += s.mods[q].fails;
            r.mods[q].first.insert(r.mods[q].first.end(), s.mods[q].first.begin(), s.mods[q].first.end());
        }
    }
    for (auto& m : r.mods) {  // each thread's list is its lexicographically smallest failures
        std::sort(m.first.begin(), m.first.end(),
                  [](const Fail& x, const Fail& y) { return x.i != y.i ? x.i < y.i : x.j < y.j; });
        if (m.first.size() > maxrep) m.first.resize(maxrep);
    }
    return r;
}

static std::vector<uint64_t> pack(const std::vector<std::vector<int64_t>>& H, bool transpose, size_t stride) {
    size_t n = H.size();
    std::vector<uint64_t> W(n * stride, 0);
    for (size_t i = 0; i < n; ++i)
        for (size_t j = 0; j < n; ++j) {
            int64_t v = transpose ? H[j][i] : H[i][j];
            if (v == -1) W[i * stride + j / 64] |= uint64_t(1) << (j % 64);
        }
    return W;
}

static int v2(int64_t g) { return g == 0 ? -1 : std::countr_zero(uint64_t(g)); }

static std::string side_json(const Side& s, size_t n, bool hist) {
    std::ostringstream o;
    o << "{\"pairs\": " << s.pairs << ", \"gcd\": " << s.gcd << ", \"v2_gcd\": ";
    if (s.gcd == 0) o << "null"; else o << v2(s.gcd);
    o << ", \"moduli\": {";
    for (size_t q = 0; q < s.mods.size(); ++q) {
        const auto& m = s.mods[q];
        o << (q ? ", " : "") << "\"" << m.M << "\": {\"pass\": " << (m.fails == 0 ? "true" : "false")
          << ", \"failing_pairs\": " << m.fails << ", \"first_failures\": [";
        for (size_t k = 0; k < m.first.size(); ++k)
            o << (k ? ", " : "") << "[" << m.first[k].i << ", " << m.first[k].j << ", " << m.first[k].ip << "]";
        o << "]}";
    }
    o << "}";
    if (hist) {
        o << ", \"histogram\": {";
        bool first = true;
        for (size_t k = 0; k <= n; ++k)
            if (s.hist[k]) { o << (first ? "" : ", ") << "\"" << int64_t(2 * k) - int64_t(n) << "\": " << s.hist[k]; first = false; }
        o << "}";
    }
    o << "}";
    return o.str();
}

int main(int argc, char** argv) {
    std::string file, jsonOut;
    std::vector<int64_t> Ms;
    bool rowsOnly = false, hist = false;
    size_t maxrep = 5, packedN = 0;
    unsigned T = std::max(1u, std::thread::hardware_concurrency());
    try {
        for (int k = 1; k < argc; ++k) {
            std::string a = argv[k];
            auto val = [&]() -> std::string { if (k + 1 >= argc) bad("missing value for " + a); return argv[++k]; };
            if (a == "-m" || a == "--modulus") {
                std::string v = val();
                char* end = nullptr;
                long long M = std::strtoll(v.c_str(), &end, 10);
                if (*end != '\0' || M < 0) bad("modulus must be an integer >= 0, got " + v);
                Ms.push_back(M);
            } else if (a == "--rows-only") rowsOnly = true;
            else if (a == "--hist") hist = true;
            else if (a == "--max-report") maxrep = std::stoul(val());
            else if (a == "--threads") T = std::max(1, std::stoi(val()));
            else if (a == "--json") jsonOut = val();
            else if (a == "--packed") {
                std::string v = val();
                char* end = nullptr;
                long long N = std::strtoll(v.c_str(), &end, 10);
                if (*end != '\0' || N < 1 || N > (1LL << 22)) bad("--packed order must be in 1..4194304, got " + v);
                packedN = size_t(N);
            }
            else if (a == "-h" || a == "--help") {
                std::cout << "usage: mhcheck FILE [--packed N] [-m M]... [--rows-only] [--max-report K] [--threads T] [--hist] [--json OUT]\n";
                return 0;
            } else if (!a.empty() && a[0] == '-') bad("unknown option " + a);
            else if (file.empty()) file = a;
            else bad("more than one input file");
        }
        if (file.empty()) bad("no input file (see --help)");
        size_t n = 0, stride = 0;
        std::vector<uint64_t> W, WT;  // packed rows of H and of H^T; bit j of row i is 1 iff entry is -1
        if (packedN) {
            n = packedN;
            W = read_packed(file, n);
            stride = (n + 63) / 64;
            if (!rowsOnly) WT = transpose_packed(W, n, stride);
        } else {
            std::ifstream f(file, std::ios::binary);
            if (!f) bad("cannot open " + file);
            std::vector<unsigned char> buf((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
            bool npy = buf.size() >= 6 && std::memcmp(buf.data(), "\x93NUMPY", 6) == 0;
            if (buf.size() >= 4 && std::memcmp(buf.data(), "PK\x03\x04", 4) == 0)
                bad("zip/.npz input is not supported by the C++ engine; extract the .npy member or use mhcheck.py --key");
            auto H = npy ? read_npy(buf) : read_text(std::string(buf.begin(), buf.end()));
            n = H.size();
            if (n == 0) bad("empty matrix");
            for (size_t i = 0; i < n; ++i) {
                if (H[i].size() != n) bad("not square: row " + std::to_string(i) + " has " + std::to_string(H[i].size()) +
                                          " entries, expected " + std::to_string(n));
                for (size_t j = 0; j < n; ++j)
                    if (H[i][j] != 1 && H[i][j] != -1)
                        bad("entry (" + std::to_string(i) + "," + std::to_string(j) + ") = " + std::to_string(H[i][j]) +
                            " is not +1 or -1");
            }
            stride = (n + 63) / 64;
            W = pack(H, false, stride);
            if (!rowsOnly) WT = pack(H, true, stride);
        }
        Side rows = check_side(W, n, stride, Ms, maxrep, T);
        Side cols;
        if (!rowsOnly) cols = check_side(WT, n, stride, Ms, maxrep, T);
        const uint64_t expected = uint64_t(n) * (n - 1) / 2;
        if (rows.pairs != expected || (!rowsOnly && cols.pairs != expected)) bad("internal error: incomplete pair count");

        bool allPass = true;
        for (size_t q = 0; q < Ms.size(); ++q) {
            if (rows.mods[q].fails) allPass = false;
            if (!rowsOnly && cols.mods[q].fails) allPass = false;
        }
        // human-readable summary
        std::cout << "file: " << file << "\norder n = " << n << " (entries all +-1)\n";
        auto summary = [&](const char* name, const Side& s) {
            std::cout << name << ": " << s.pairs << " pairs, gcd of off-diagonal inner products = " << s.gcd;
            if (s.gcd == 0) std::cout << "  => EXACT (all inner products vanish)\n";
            else std::cout << "  => passes exactly the moduli dividing " << s.gcd << " (largest power of 2: "
                           << (int64_t(1) << v2(s.gcd)) << ")\n";
            for (auto& m : s.mods) {
                std::cout << "  mod " << (m.M == 0 ? std::string("exact") : std::to_string(m.M)) << ": "
                          << (m.fails ? "FAIL" : "PASS");
                if (m.fails) {
                    std::cout << " (" << m.fails << " failing pairs; first:";
                    for (auto& x : m.first) std::cout << " (" << x.i << "," << x.j << ")=" << x.ip;
                    std::cout << ")";
                }
                std::cout << "\n";
            }
        };
        summary("rows    H H^T", rows);
        if (!rowsOnly) summary("columns H^T H", cols);
        if (!Ms.empty()) std::cout << "VERDICT: " << (allPass ? "PASS" : "FAIL") << "\n";
        if (!jsonOut.empty()) {
            std::ofstream o(jsonOut);
            o << "{\"engine\": \"mhcheck.cpp\", \"file\": \"" << file << "\", \"n\": " << n << ", \"moduli\": [";
            for (size_t q = 0; q < Ms.size(); ++q) o << (q ? ", " : "") << Ms[q];
            o << "], \"rows\": " << side_json(rows, n, hist);
            if (!rowsOnly) o << ", \"columns\": " << side_json(cols, n, hist);
            o << ", \"pass\": " << (allPass ? "true" : "false") << "}\n";
        }
        return allPass ? 0 : 1;
    } catch (const Malformed& e) {
        std::cerr << "MALFORMED: " << e.msg << "\n";
        if (!jsonOut.empty()) {
            std::ofstream o(jsonOut);
            o << "{\"engine\": \"mhcheck.cpp\", \"file\": \"" << file << "\", \"malformed\": true}\n";
        }
        return 2;
    } catch (const std::exception& e) {
        std::cerr << "MALFORMED: " << e.what() << "\n";
        return 2;
    }
}
