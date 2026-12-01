/* Unrestricted mod-256 GS search on Z_167 (four +-1 words, combined PAF == 0 mod 256 at all u != 0).
   2-adic progressive annealing: level k (3..8): cost = sum_u (d_k(u)/4)^2, d_k = circular distance of
   P(u) to 2^k Z.  When level-k cost hits 0, k++.  Single flips with O(83) incremental delta.
   usage: gs167 seed maxsec [T0]   prints SOLUTION line with the four words on success. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#define V 167
#define H 83
static int w[4][V], P[H+1];
static uint64_t s0,s1;
static inline uint64_t rnd(void){uint64_t a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>17)^(b>>26);return s1+b;}
static inline double ur(void){return (rnd()>>11)*(1.0/9007199254740992.0);}
static int K, kstart; static double decay, Tmin; static int gbestBad=999;
static inline int dist(int p){int m=1<<K; int r=((p%m)+m)%m; return r<m-r?r:m-r;}
static inline long cst(int p){int d=dist(p)>>2; return (long)d*d;}
int main(int argc,char**argv){
  uint64_t seed=strtoull(argv[1],0,10); double maxsec=atof(argv[2]); double T0=argc>3?atof(argv[3]):2.0; kstart=argc>4?atoi(argv[4]):3; decay=argc>5?atof(argv[5]):0.9999; Tmin=argc>6?atof(argv[6]):0.5;
  s0=seed*0x9E3779B97F4A7C15ULL+1; s1=seed^0xD1B54A32D192ED03ULL; for(int i=0;i<20;i++) rnd();
  clock_t t0=clock(); long iter=0; int restarts=0, bestK=0;
  while((double)(clock()-t0)/CLOCKS_PER_SEC<maxsec){
    for(int i=0;i<4;i++) for(int x=0;x<V;x++) w[i][x]=(rnd()&1)?1:-1;
    for(int u=1;u<=H;u++){int s=0; for(int i=0;i<4;i++) for(int x=0;x<V;x++) s+=w[i][x]*w[i][(x+u)%V]; P[u]=s;}
    K=kstart; long C=0; long bestC=1L<<60; int bestBad=999; for(int u=1;u<=H;u++) C+=cst(P[u]);
    double T=T0; long stall=0;
    while(stall<200000000){
      if(C==0){ if(K>bestK){bestK=K; fprintf(stderr,"seed %llu restart %d reached level %d at iter %ld\n",(unsigned long long)seed,restarts,K,iter);}
        if(K==8){
          printf("SOLUTION");for(int i=0;i<4;i++){printf(" ");for(int x=0;x<V;x++)putchar(w[i][x]>0?'+':'-');}printf("\n");fflush(stdout);return 0;}
        K++; C=0; for(int u=1;u<=H;u++) C+=cst(P[u]); stall=0; continue; }
      int i=rnd()&3, x=rnd()%V; int wx=w[i][x];
      long dC=0; static int dP[H+1];
      for(int u=1;u<=H;u++){int a=(x+u)%V,b=(x-u+V)%V; dP[u]=-2*wx*(w[i][a]+w[i][b]); dC+=cst(P[u]+dP[u])-cst(P[u]);}
      iter++; stall++;
      if(dC<=0 || ur()<exp(-dC/T)){ w[i][x]=-wx; for(int u=1;u<=H;u++) P[u]+=dP[u]; if(dC<0) stall=0; C+=dC; }
      if(C<bestC){bestC=C; int nb=0; for(int u=1;u<=H;u++) nb+=dist(P[u])!=0; if(K==8&&nb<gbestBad){gbestBad=nb; fprintf(stderr,"seed %llu restart %d level 8 best bad classes %d (cost %ld) iter %ld\n",(unsigned long long)seed,restarts,nb,C,iter);} }
      if((iter&1023)==0){ T*=decay; if(T<Tmin){ T=T0; } }
      if((double)(clock()-t0)/CLOCKS_PER_SEC>maxsec) break;
    }
    restarts++;
  }
  fprintf(stderr,"seed %llu done: restarts %d iters %ld best level %d\n",(unsigned long long)seed,restarts,iter,bestK);
  return 1;
}
