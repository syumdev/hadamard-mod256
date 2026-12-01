// DFS for amicable pairs with meet-in-the-middle row generation.
// N fixed (t x t). Row i of M: +-1 on supp(N_i) (x entries), 0 on nz0 positions chosen among the others,
// +-2 on the rest (y entries). Constraints vs earlier rows j: Mi.Mj = 0, Mi.Nj = Ni.Mj.
// stdin: t nz0 seed branch maxnodes samplecap ; N.  stdout: M.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int t, nz0, BR, CAP; static long long maxnodes, nodes; static int N[64][64], M[64][64], order[64];
static uint64_t s_; static uint64_t rnd(){ s_ ^= s_ << 13; s_ ^= s_ >> 7; s_ ^= s_ << 17; return s_; }
typedef struct { signed char v[64]; } Row;
static Row *cand[64]; static int ncand[64];
// hash map from constraint vector (up to 2*64 shorts) -> list of half assignments
#define HB 20
typedef struct { uint64_t key; int idx; int next; } Ent;
static Ent *ents; static int *head; static int nent;
static uint64_t hvec(const int *v, int L){ uint64_t h = 1469598103934665603ULL; for (int a = 0; a < L; a++){ h ^= (uint64_t)(v[a] + 100000); h *= 1099511628211ULL; } return h; }
static void push(int lev, Row *r){
    int c = ncand[lev];
    if (c < CAP) cand[lev][c] = *r; else { long q = rnd() % (c + 1); if (q < CAP) cand[lev][q] = *r; }
    ncand[lev] = c + 1;
}
static void gen(int lev){
    int i = order[lev]; ncand[lev] = 0;
    int X[64], nx = 0, F[64], nf = 0;
    for (int k = 0; k < t; k++){ if (N[i][k]) X[nx++] = k; else F[nf++] = k; }
    int L = 2 * lev; int tgt[128];
    for (int l = 0; l < lev; l++){ int j = order[l]; int d = 0; for (int k = 0; k < t; k++) d += N[i][k] * M[j][k]; tgt[2*l] = 0; tgt[2*l+1] = d; }
    int comb[64]; for (int a = 0; a < nz0; a++) comb[a] = a;
    // to limit work when there are many zero-subsets, visit subsets in random order via random sampling when too many
    long long nsub = 1; for (int a = 0; a < nz0; a++){ nsub = nsub * (nf - a) / (a + 1); }
    int sample_subsets = nsub > 4000; long long iters = sample_subsets ? 4000 : nsub;
    for (long long it = 0; it < iters; it++){
        int isz[64] = {0};
        if (sample_subsets){ int pool[64]; for (int a = 0; a < nf; a++) pool[a] = F[a];
            for (int a = 0; a < nz0; a++){ int q = a + rnd() % (nf - a); int tmp = pool[a]; pool[a] = pool[q]; pool[q] = tmp; isz[pool[a]] = 1; } }
        else { for (int a = 0; a < nz0; a++) isz[F[comb[a]]] = 1; }
        // variable positions with weights
        int V[64], w[64], nv = 0;
        for (int a = 0; a < nx; a++){ V[nv] = X[a]; w[nv++] = 1; }
        for (int a = 0; a < nf; a++) if (!isz[F[a]]){ V[nv] = F[a]; w[nv++] = 2; }
        int h1 = nv / 2, h2 = nv - h1;
        // contribution vectors per variable: for each constraint l: (M_j[k], N_j[k]) * w
        // enumerate first half
        nent = 0; memset(head, -1, sizeof(int) << HB);
        int vec[128];
        for (int m1 = 0; m1 < (1 << h1); m1++){
            for (int a = 0; a < L; a++) vec[a] = 0;
            for (int b = 0; b < h1; b++){ int sg = (m1 >> b & 1) ? -1 : 1; int k = V[b];
                for (int l = 0; l < lev; l++){ int j = order[l]; vec[2*l] += sg * w[b] * M[j][k]; vec[2*l+1] += sg * w[b] * N[j][k]; } }
            uint64_t key = hvec(vec, L); int hb = key & ((1 << HB) - 1);
            ents[nent].key = key; ents[nent].idx = m1; ents[nent].next = head[hb]; head[hb] = nent++;
        }
        for (int m2 = 0; m2 < (1 << h2); m2++){
            for (int a = 0; a < L; a++) vec[a] = tgt[a];
            for (int b = 0; b < h2; b++){ int sg = (m2 >> b & 1) ? -1 : 1; int k = V[h1 + b];
                for (int l = 0; l < lev; l++){ int j = order[l]; vec[2*l] -= sg * w[h1+b] * M[j][k]; vec[2*l+1] -= sg * w[h1+b] * N[j][k]; } }
            uint64_t key = hvec(vec, L); int hb = key & ((1 << HB) - 1);
            for (int e = head[hb]; e >= 0; e = ents[e].next){
                if (ents[e].key != key) continue;
                int m1 = ents[e].idx; Row r; memset(&r, 0, sizeof r);
                for (int b = 0; b < h1; b++) r.v[V[b]] = ((m1 >> b & 1) ? -1 : 1) * w[b];
                for (int b = 0; b < h2; b++) r.v[V[h1+b]] = ((m2 >> b & 1) ? -1 : 1) * w[h1+b];
                // exact recheck
                int ok = 1; for (int l = 0; l < lev && ok; l++){ int j = order[l]; int d = 0, e2 = 0;
                    for (int k = 0; k < t; k++){ d += r.v[k] * M[j][k]; e2 += r.v[k] * N[j][k] - N[i][k] * M[j][k]; } if (d || e2) ok = 0; }
                if (ok) push(lev, &r);
            }
        }
        if (!sample_subsets){ int a = nz0 - 1; while (a >= 0 && comb[a] == nf - nz0 + a) a--; if (a < 0) break; comb[a]++; for (int b = a + 1; b < nz0; b++) comb[b] = comb[b-1] + 1; if (nz0 == 0) break; }
    }
    if (ncand[lev] > CAP) ncand[lev] = CAP;
}
static int rec(int lev){
    if (lev == t) return 1;
    if (++nodes > maxnodes) return -1;
    gen(lev); int c = ncand[lev], i = order[lev];
    for (int q = 0; q < c && q < BR; q++){
        int z = q + rnd() % (c - q); Row tmp = cand[lev][q]; cand[lev][q] = cand[lev][z]; cand[lev][z] = tmp;
        for (int k = 0; k < t; k++) M[i][k] = cand[lev][q].v[k];
        int r = rec(lev + 1); if (r) return r;
        gen(lev); c = ncand[lev];   // regenerate (buffer reused by deeper levels? no: per-level buffers) 
    }
    return 0;
}
int main(){
    long long seed; if (scanf("%d %d %lld %d %lld %d", &t, &nz0, &seed, &BR, &maxnodes, &CAP) != 6) return 1;
    s_ = seed * 0x9E3779B97F4A7C15ULL + 11;
    for (int i = 0; i < t; i++) for (int j = 0; j < t; j++) scanf("%d", &N[i][j]);
    for (int l = 0; l < t; l++) cand[l] = malloc(sizeof(Row) * CAP);
    ents = malloc(sizeof(Ent) << 22); head = malloc(sizeof(int) << HB);
    for (int restart = 0; ; restart++){
        for (int l = 0; l < t; l++) order[l] = l;
        for (int l = t - 1; l > 0; l--){ int z = rnd() % (l + 1); int tmp = order[l]; order[l] = order[z]; order[z] = tmp; }
        nodes = 0; int r = rec(0);
        if (r == 1){ for (int i = 0; i < t; i++){ for (int k = 0; k < t; k++) printf("%d ", M[i][k]); printf("\n"); } return 0; }
        if (restart % 20 == 0){ fprintf(stderr, "restart %d\n", restart); fflush(stderr); }
    }
}
