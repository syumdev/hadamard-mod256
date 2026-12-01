// DFS for amicable pairs: N fixed; row i of M: +-1 on supp(N_i), 0 on y0 chosen positions, +-2 elsewhere.
// Constraints with earlier rows j: Mi.Mj = 0 and Mi.Nj = Ni.Mj.  stdin: t y0 seed branch maxnodes ; N.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int t, nz0, BR; static int N[64][64], M[64][64], order[64]; static long long nodes, maxnodes;
static uint64_t s_; static uint64_t rnd(){ s_ ^= s_ << 13; s_ ^= s_ >> 7; s_ ^= s_ << 17; return s_; }
#define MAXC 4096
typedef struct { signed char v[64]; } Row;
static Row *cbuf[64];
static int gen(int lev){            // enumerate candidates for row order[lev]; keep a random sample of size <= MAXC
    int i = order[lev]; int X[64], nx = 0, F[64], nf = 0;
    for (int k = 0; k < t; k++){ if (N[i][k]) X[nx++] = k; else F[nf++] = k; }
    int cnt = 0; Row r;
    // iterate y0-subsets of F via combination indices
    int comb[64]; for (int a = 0; a < nz0; a++) comb[a] = a;
    while (1){
        int isz[64] = {0}; for (int a = 0; a < nz0; a++) isz[F[comb[a]]] = 1;
        int Y[64], ny = 0; for (int a = 0; a < nf; a++) if (!isz[F[a]]) Y[ny++] = F[a];
        for (int xs = 0; xs < (1 << nx); xs++){
            memset(&r, 0, sizeof r);
            for (int a = 0; a < nx; a++) r.v[X[a]] = (xs >> a & 1) ? -1 : 1;
            for (int ys = 0; ys < (1 << ny); ys++){
                for (int a = 0; a < ny; a++) r.v[Y[a]] = (ys >> a & 1) ? -2 : 2;
                int ok = 1;
                for (int l = 0; l < lev && ok; l++){ int j = order[l]; int d = 0, e = 0;
                    for (int k = 0; k < t; k++){ d += r.v[k]*M[j][k]; e += r.v[k]*N[j][k] - N[i][k]*M[j][k]; }
                    if (d || e) ok = 0; }
                if (!ok) continue;
                if (cnt < MAXC) cbuf[lev][cnt] = r; else { long q = rnd() % (cnt + 1); if (q < MAXC) cbuf[lev][q] = r; }
                cnt++;
            }
        }
        int a = nz0 - 1; while (a >= 0 && comb[a] == nf - nz0 + a) a--; if (a < 0) break; comb[a]++; for (int b = a + 1; b < nz0; b++) comb[b] = comb[b-1] + 1;
        if (nz0 == 0) break;
    }
    return cnt < MAXC ? cnt : MAXC;
}
static int rec(int lev){
    if (lev == t) return 1;
    if (++nodes > maxnodes) return -1;
    int c = gen(lev); int i = order[lev];
    for (int q = 0; q < c && q < BR; q++){
        int z = q + rnd() % (c - q); Row tmp = cbuf[lev][q]; cbuf[lev][q] = cbuf[lev][z]; cbuf[lev][z] = tmp;
        for (int k = 0; k < t; k++) M[i][k] = cbuf[lev][q].v[k];
        int r = rec(lev + 1); if (r) return r;
    }
    return 0;
}
int main(){
    long long seed; if (scanf("%d %d %lld %d %lld", &t, &nz0, &seed, &BR, &maxnodes) != 5) return 1; s_ = seed * 0x9E3779B97F4A7C15ULL + 7;
    for (int i = 0; i < t; i++) for (int j = 0; j < t; j++) scanf("%d", &N[i][j]);
    for (int l = 0; l < t; l++) cbuf[l] = malloc(sizeof(Row) * MAXC);
    for (int restart = 0; restart < 100000000; restart++){
        for (int l = 0; l < t; l++) order[l] = l;
        for (int l = t - 1; l > 0; l--){ int z = rnd() % (l + 1); int tmp = order[l]; order[l] = order[z]; order[z] = tmp; }
        nodes = 0; int r = rec(0);
        if (r == 1){ for (int i = 0; i < t; i++){ for (int k = 0; k < t; k++) printf("%d ", M[i][k]); printf("\n"); } return 0; }
        if (restart % 100 == 0) fprintf(stderr, "restart %d\n", restart);
    }
    return 1;
}
