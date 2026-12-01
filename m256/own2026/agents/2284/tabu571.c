/* SA in orbit space for mod-256 GS on Z_571 (Lemma A, k=1): 4 words constant on H-orbits (cells c),
   combined PAF == 0 (mod 256) on every constraint class.  Incremental per-flip updates.
   usage: sa571 file.bin seed maxsec T0 Tend sweepsPerRestart   ; prints masks (cells as 0/1 strings) on hit */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
static uint64_t S[2];
static inline uint64_t rnd(void){uint64_t a=S[0],b=S[1];S[0]=b;a^=a<<23;S[1]=a^b^(a>>17)^(b>>26);return S[1]+b;}
static inline double urand(void){return (rnd()>>11)*(1.0/9007199254740992.0);}
int c,R; int *N; int *Msym; /* Msym[r][i][j] = N[r][i][j]+N[r][j][i] (j!=i), 0 on diag */
static inline int circ(int v){int x=((v%256)+256)%256; if(x>=128)x-=256; return x;}
static inline long f(int v){int x=circ(v)/4; return (long)x*x;}
int main(int argc,char**argv){
  FILE*fp=fopen(argv[1],"rb"); int hd[2]; fread(hd,4,2,fp); c=hd[0];R=hd[1];
  N=malloc(sizeof(int)*R*c*c); fread(N,4,(size_t)R*c*c,fp); fclose(fp);
  Msym=malloc(sizeof(int)*R*c*c);
  for(int r=0;r<R;r++)for(int i=0;i<c;i++)for(int j=0;j<c;j++) Msym[(r*c+i)*c+j]= (i==j)?0:N[(r*c+i)*c+j]+N[(r*c+j)*c+i];
  uint64_t seed=strtoull(argv[2],0,10); double maxsec=atof(argv[3]); double T0=atof(argv[4]),T1=atof(argv[5]); long sweeps=atol(argv[6]);
  S[0]=seed*0x9E3779B97F4A7C15ULL+3; S[1]=seed^0xD1B54A32D192ED03ULL; for(int i=0;i<20;i++)rnd();
  int nv=4*c; int *s=malloc(sizeof(int)*nv); int *P=malloc(sizeof(int)*4*R); int *G=malloc(sizeof(int)*4*c*R); int *C=malloc(sizeof(int)*R);
  clock_t t0=clock(); long restarts=0; long bestever=1L<<60; long hist[8]={0};
  while((double)(clock()-t0)/CLOCKS_PER_SEC<maxsec){
    restarts++;
    for(int v=0;v<nv;v++) s[v]=(rnd()&1)?1:-1;
    for(int k=0;k<4;k++) for(int r=0;r<R;r++){ long p=0; for(int i=0;i<c;i++)for(int j=0;j<c;j++) p+=(long)s[k*c+i]*s[k*c+j]*N[(r*c+i)*c+j]; P[k*R+r]=(int)p; }
    for(int k=0;k<4;k++) for(int i=0;i<c;i++) for(int r=0;r<R;r++){ long g=0; for(int j=0;j<c;j++) g+=(long)Msym[(r*c+i)*c+j]*s[k*c+j]; G[(k*c+i)*R+r]=(int)g; }
    long cost=0; for(int r=0;r<R;r++){ C[r]=P[r]+P[R+r]+P[2*R+r]+P[3*R+r]; cost+=f(C[r]); }
    long best=cost; long steps=sweeps*nv; static long tabu_until[4096]; memset(tabu_until,0,sizeof(tabu_until));
    int ten=(int)T0; 
    for(long st=0;st<steps;st++){
      long bd=1L<<60; int bv=-1; int nb=0;
      for(int v=0;v<nv;v++){ int k=v/c,i=v%c; int sv=s[v]; int *g=&G[(k*c+i)*R]; long dc=0;
        for(int r=0;r<R;r++){ int d=-2*sv*g[r]; dc+=f(C[r]+d)-f(C[r]); }
        if(tabu_until[v]>st && cost+dc>=best) continue;
        if(dc<bd){bd=dc;bv=v;nb=1;} else if(dc==bd){ nb++; if(rnd()%nb==0) bv=v; } }
      if(bv<0) continue;
      { int v=bv; int k=v/c,i=v%c; int sv=s[v]; int *g=&G[(k*c+i)*R];
        for(int r=0;r<R;r++){ int d=-2*sv*g[r]; C[r]+=d; P[k*R+r]+=d; }
        cost+=bd; s[v]=-sv; tabu_until[v]=st+ten+(rnd()%ten);
        for(int j=0;j<c;j++){ if(j==i) continue; int *gj=&G[(k*c+j)*R]; for(int r=0;r<R;r++) gj[r]+= Msym[(r*c+j)*c+i]*(-2*sv); } }
      if(cost<8) hist[cost]++;
      if(cost<best)best=cost;
      if(cost==0){
          printf("HIT seed=%llu restart=%ld\n",(unsigned long long)seed,restarts);
          for(int kk=0;kk<4;kk++){ for(int ii=0;ii<c;ii++) putchar(s[kk*c+ii]>0?'0':'1'); putchar('\n'); }
          fflush(stdout); return 0; }
    }
    if(best<bestever)bestever=best;
    if(restarts%20==0){fprintf(stderr,"restarts=%ld bestever=%ld t=%.0fs hist1..7 %ld %ld %ld %ld %ld %ld %ld\n",restarts,bestever,(double)(clock()-t0)/CLOCKS_PER_SEC,hist[1],hist[2],hist[3],hist[4],hist[5],hist[6],hist[7]);}
  }
  fprintf(stderr,"fail restarts=%ld bestever=%ld\n",restarts,bestever); return 1;
}
