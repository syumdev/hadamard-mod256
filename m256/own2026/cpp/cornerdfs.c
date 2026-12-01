// Corner search: find rows r_k, cols c_k, signs a_k, b_k with a_i H[r_i][c_j] b_j = P[i][j] where P != 0.
// stdin: n t seed maxnodes  then H (n*n chars '+'/'-' rows), then P (t*t ints in {-1,0,1}).
// stdout: "OK" then rows, rowsigns, cols, colsigns ; or "FAIL".
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
static int n, t, W; static u64 *Rpos, *Cpos;   // Rpos[r] bitset over columns where H[r][c]=+1 ; Cpos[c] over rows
static int P[64][64]; static int R[64], RS[64], C[64], CS[64];
static long long nodes, maxnodes; static u64 rng_s;
static u64 rnd(void){ rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17; return rng_s; }
static u64 *buf;
// candidates: positions in bitset acc (size W words) ; returns count into out (shuffled sample up to cap)
static int collect(u64 *acc, int *out, int cap, int nbits){
    int cnt = 0;
    for (int w = 0; w < W; w++){ u64 x = acc[w]; while (x){ int b = __builtin_ctzll(x); x &= x - 1; int id = w*64+b; if (id >= nbits) break;
        if (cnt < cap) out[cnt++] = id; else { int j = rnd() % (cnt+1); if (j < cap) out[j] = id; cnt++; } } }
    return cnt < cap ? cnt : cap;
}
static int BR = 8;
static int rec(int k){
    if (++nodes > maxnodes) return -1;
    if (k == t) return 1;
    // add column k given rows 0..k-1
    int cand[64*2], sg[64*2], nc = 0;
    for (int s = 1; s >= -1; s -= 2){
        u64 *acc = buf + (size_t)k*4*W; for (int w = 0; w < W; w++) acc[w] = ~0ULL;
        for (int i = 0; i < k; i++){ if (!P[i][k]) continue; int want = RS[i]*P[i][k]*s;
            u64 *bs = Rpos + (size_t)R[i]*W; if (want > 0) for (int w = 0; w < W; w++) acc[w] &= bs[w]; else for (int w = 0; w < W; w++) acc[w] &= ~bs[w]; }
        int tmp[64]; int m = collect(acc, tmp, BR, n);
        for (int q = 0; q < m; q++){ cand[nc] = tmp[q]; sg[nc++] = s; }
    }
    for (int q = 0; q < nc; q++){ int j = rnd() % nc; int a = cand[q], b = sg[q]; cand[q] = cand[j]; sg[q] = sg[j]; cand[j] = a; sg[j] = b; }
    for (int q = 0; q < nc && q < BR; q++){
        int c = cand[q], used = 0; for (int j = 0; j < k; j++) if (C[j] == c) used = 1; if (used) continue;
        C[k] = c; CS[k] = sg[q];
        int rc[128], rsg[128], nr = 0;
        for (int s = 1; s >= -1; s -= 2){
            u64 *acc = buf + ((size_t)k*4+2)*W; for (int w = 0; w < W; w++) acc[w] = ~0ULL;
            for (int j = 0; j <= k; j++){ if (!P[k][j]) continue; int want = CS[j]*P[k][j]*s;
                u64 *bs = Cpos + (size_t)C[j]*W; if (want > 0) for (int w = 0; w < W; w++) acc[w] &= bs[w]; else for (int w = 0; w < W; w++) acc[w] &= ~bs[w]; }
            int tmp[64]; int m = collect(acc, tmp, BR, n);
            for (int z = 0; z < m; z++){ rc[nr] = tmp[z]; rsg[nr++] = s; }
        }
        for (int z = 0; z < nr; z++){ int j = rnd() % nr; int a = rc[z], b = rsg[z]; rc[z] = rc[j]; rsg[z] = rsg[j]; rc[j] = a; rsg[j] = b; }
        for (int z = 0; z < nr && z < BR; z++){
            int r = rc[z], used2 = 0; for (int i = 0; i < k; i++) if (R[i] == r) used2 = 1; if (used2) continue;
            R[k] = r; RS[k] = rsg[z];
            int res = rec(k + 1); if (res) return res;
        }
    }
    return 0;
}
int main(void){
    long long seed; if (scanf("%d %d %lld %lld", &n, &t, &seed, &maxnodes) != 4) return 1;
    rng_s = seed * 2654435761ULL + 88172645463325252ULL;
    W = (n + 63) / 64;
    Rpos = calloc((size_t)n*W, 8); Cpos = calloc((size_t)n*W, 8); buf = calloc((size_t)64*4*W, 8);
    char *line = malloc(n + 8);
    for (int r = 0; r < n; r++){ if (scanf("%s", line) != 1) return 1;
        for (int c = 0; c < n; c++) if (line[c] == '+'){ Rpos[(size_t)r*W + c/64] |= 1ULL << (c%64); Cpos[(size_t)c*W + r/64] |= 1ULL << (r%64); } }
    for (int i = 0; i < t; i++) for (int j = 0; j < t; j++) scanf("%d", &P[i][j]);
    // mask out padding bits beyond n
    for (int restart = 0; restart < 1000000; restart++){
        nodes = 0; BR = 3 + (int)(rnd() % 10);
        int res = rec(0);
        if (res == 1){ printf("OK\n"); for (int i = 0; i < t; i++) printf("%d ", R[i]); printf("\n"); for (int i = 0; i < t; i++) printf("%d ", RS[i]); printf("\n");
            for (int i = 0; i < t; i++) printf("%d ", C[i]); printf("\n"); for (int i = 0; i < t; i++) printf("%d ", CS[i]); printf("\n"); return 0; }
    }
    printf("FAIL\n"); return 0;
}
