// Simulated annealing for an amicable pair: N fixed (given), M with |M| = 1 on supp(N),
// |M| in {0,2} elsewhere with exactly nzero zeros per row.  Energy = sum_{i<j} (Mi.Mj)^2 + (Mi.Nj - Ni.Mj)^2.
// stdin: t nzero seed iters ; N (t*t).  stdout: M (t*t) on success.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static int t, nzero; static int N[64][64], M[64][64];
static uint64_t s_; static uint64_t rnd(){ s_ ^= s_ << 13; s_ ^= s_ >> 7; s_ ^= s_ << 17; return s_; }
static double U(){ return (rnd() >> 11) * (1.0/9007199254740992.0); }
static long energy(){ long E = 0; for (int i = 0; i < t; i++) for (int j = i+1; j < t; j++){ long a = 0, b = 0; for (int k = 0; k < t; k++){ a += M[i][k]*M[j][k]; b += M[i][k]*N[j][k] - N[i][k]*M[j][k]; } E += a*a + b*b; } return E; }
static long rowE(int i){ long E = 0; for (int j = 0; j < t; j++){ if (j == i) continue; long a = 0, b = 0; for (int k = 0; k < t; k++){ a += M[i][k]*M[j][k]; b += M[i][k]*N[j][k] - N[i][k]*M[j][k]; } E += a*a + b*b; } return E; }
int main(){
    long long seed, iters; if (scanf("%d %d %lld %lld", &t, &nzero, &seed, &iters) != 4) return 1; s_ = seed*0x9E3779B97F4A7C15ULL + 1;
    for (int i = 0; i < t; i++) for (int j = 0; j < t; j++) scanf("%d", &N[i][j]);
    for (int restart = 0; restart < 100000; restart++){
        for (int i = 0; i < t; i++){ int nz[64], c = 0; for (int j = 0; j < t; j++){ if (N[i][j]) M[i][j] = (rnd()&1)?1:-1; else { M[i][j] = (rnd()&1)?2:-2; nz[c++] = j; } }
            for (int z = 0; z < nzero; z++){ int q = z + rnd() % (c - z); int tmp = nz[z]; nz[z] = nz[q]; nz[q] = tmp; M[i][nz[z]] = 0; } }
        long E = energy(); double T = 20.0;
        for (long long it = 0; it < iters && E > 0; it++){
            int i = rnd() % t, j = rnd() % t; long before = rowE(i);
            int old_j = M[i][j], k2 = -1, old_k2 = 0;
            if (N[i][j]) M[i][j] = -M[i][j];
            else if (M[i][j] != 0 && (rnd() & 3)) M[i][j] = -M[i][j];
            else { // move a zero: pick another non-N position with opposite zero-status and swap
                int cand[64], c = 0; for (int k = 0; k < t; k++) if (!N[i][k] && k != j && ((M[i][k] == 0) != (M[i][j] == 0))) cand[c++] = k;
                if (!c) continue; k2 = cand[rnd() % c]; old_k2 = M[i][k2];
                if (M[i][j] == 0){ M[i][j] = (rnd()&1)?2:-2; M[i][k2] = 0; } else { M[i][k2] = (rnd()&1)?2:-2; M[i][j] = 0; }
            }
            long after = rowE(i); long dE = after - before;
            if (dE <= 0 || U() < exp(-dE / T)) E += dE; else { M[i][j] = old_j; if (k2 >= 0) M[i][k2] = old_k2; }
            T *= 0.9999995; if (T < 0.3) T = 0.3;
        }
        if (E == 0){ for (int i = 0; i < t; i++){ for (int j = 0; j < t; j++) printf("%d ", M[i][j]); printf("\n"); } return 0; }
        fprintf(stderr, "restart %d E=%ld\n", restart, E);
    }
    return 1;
}
