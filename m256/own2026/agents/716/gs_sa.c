/* Mod-256 relaxed Goethals-Seidel search over Z_n (n odd).
 * Find four +-1 sequences a_0..a_3 of length n with
 *   sum_i PAF_i(u) == 0 (mod M) for all u != 0.
 * Simulated annealing with single-flip moves; energy = sum_{u=1}^{(n-1)/2} d(T(u))^2,
 * d = signed distance of T(u) to nearest multiple of M.
 * No target data is read: random start from the given seed.
 * Usage: gs_sa n M seed maxsec [T0] [sweeps_per_restart]
 * Output (on success): four lines of '+'/'-' to stdout, log to stderr. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>

static unsigned long long rs;
static inline unsigned long long rnd(void){ rs ^= rs<<13; rs ^= rs>>7; rs ^= rs<<17; return rs; }
static inline double urand(void){ return (rnd()>>11)*(1.0/9007199254740992.0); }

int n, M, H;
int a[4][1024];
int P[4][1024];
int T[1024];
static inline int dist(int t){ int r = ((t % M) + M) % M; if (r > M/2) r -= M; return r; }
long energy(void){ long e=0; for(int u=1;u<=H;u++){ int d=dist(T[u]); e+= (long)d*d;} return e; }
void recompute(void){
  for(int u=0;u<=H;u++){ T[u]=0; }
  for(int i=0;i<4;i++) for(int u=0;u<=H;u++){ int s=0; for(int x=0;x<n;x++) s+=a[i][x]*a[i][(x+u)%n]; P[i][u]=s; T[u]+=s; }
}
int main(int argc,char**argv){
  n=atoi(argv[1]); M=atoi(argv[2]); rs=strtoull(argv[3],0,10)*2654435761ULL+12345; double maxsec=atof(argv[4]);
  double T0 = argc>5?atof(argv[5]):2000.0; long sweeps = argc>6?atol(argv[6]):200000000L;
  H=(n-1)/2;
  time_t st=time(0); long restarts=0; long best_ever=1L<<60;
  int dP[1024];
  while(difftime(time(0),st)<maxsec){
    for(int i=0;i<4;i++) for(int x=0;x<n;x++) a[i][x]=(rnd()&1)?1:-1;
    recompute(); long E=energy(); long best=E; restarts++;
    for(long it=0; it<sweeps; it++){
      double temp = T0*(1.0 - (double)it/sweeps) + 1e-3;
      int i=rnd()%4, j=rnd()%n; int aj=a[i][j];
      long dE=0;
      for(int u=1;u<=H;u++){
        int jp=j+u; if(jp>=n) jp-=n; int jm=j-u; if(jm<0) jm+=n;
        int d=-2*aj*(a[i][jp]+a[i][jm]); dP[u]=d;
        if(d){ int o=dist(T[u]), nn=dist(T[u]+d); dE += (long)nn*nn-(long)o*o; }
      }
      if(dE<=0 || urand()<exp(-dE/temp)){
        a[i][j]=-aj; for(int u=1;u<=H;u++){ T[u]+=dP[u]; P[i][u]+=dP[u]; }
        E+=dE;
        if(E<best){ best=E; }
        if(E==0){
          recompute();
          if(energy()!=0){ fprintf(stderr,"inconsistency\n"); return 2; }
          fprintf(stderr,"FOUND restart=%ld it=%ld sec=%.0f\n",restarts,it,difftime(time(0),st));
          for(int k=0;k<4;k++){ for(int x=0;x<n;x++) putchar(a[k][x]>0?'+':'-'); putchar('\n'); }
          return 0;
        }
      }
      if((it&0xFFFFFF)==0 && it){ fprintf(stderr,"r%ld it%ld E=%ld best=%ld temp=%.1f\n",restarts,it,E,best,temp); }
    }
    if(best<best_ever) best_ever=best;
    fprintf(stderr,"restart %ld done best=%ld best_ever=%ld t=%.0f\n",restarts,best,best_ever,difftime(time(0),st));
  }
  return 1;
}
