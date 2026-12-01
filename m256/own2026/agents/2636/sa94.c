/* Own SA: 4 words on F_659 constant on cosets of the order-7 multiplier subgroup (e=94 classes + {0}).
   Goal: combined PAF == 0 mod 256 at the 47 orbit reps of <g^94,-1>. Exact integer state. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <time.h>
static int R, C; static int *M; /* M[(c*C+a)*C+b] = N_ab+N_ba (a!=b), 0 on diag */
static int *N0;
static unsigned long long rs;
static inline unsigned long long rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static inline int err(int s){ int d=((s%256)+256)%256; if(d>128) d=256-d; return d/4; }
int main(int argc,char**argv){
  long long iters=atoll(argv[1]); rs=atoll(argv[2])*2654435761ULL+1; double T0=atof(argv[3]), T1=atof(argv[4]);
  FILE*f=fopen("N94.bin","rb"); int hdr[2]; fread(hdr,4,2,f); R=hdr[0]; C=hdr[1];
  N0=malloc(sizeof(int)*R*C*C); fread(N0,4,R*C*C,f); fclose(f);
  M=malloc(sizeof(int)*R*C*C);
  for(int c=0;c<R;c++)for(int a=0;a<C;a++)for(int b=0;b<C;b++)
    M[(c*C+a)*C+b]= a==b?0: N0[(c*C+a)*C+b]+N0[(c*C+b)*C+a];
  int v[4][128]; int P[4][64]; int S[64];
  for(int restart=0;;restart++){
  for(int i=0;i<4;i++)for(int a=0;a<C;a++) v[i][a]=(rnd()&1)?1:-1;
  memset(S,0,sizeof S);
  for(int i=0;i<4;i++)for(int c=0;c<R;c++){ long s=0; for(int a=0;a<C;a++)for(int b=0;b<C;b++) s+=v[i][a]*v[i][b]*N0[(c*C+a)*C+b]; P[i][c]=s; S[c]+=s; }
  int E=0; for(int c=0;c<R;c++){int e=err(S[c]); E+=e*e;}
  int best=E; int d[64];
  for(long long it=0; it<iters; it++){
    double T=T0*pow(T1/T0,(double)it/iters);
    int i=rnd()%4, a=rnd()%C;
    int E2=0;
    for(int c=0;c<R;c++){ const int*m=&M[(c*C+a)*C]; int s=0; for(int b=0;b<C;b++) s+=m[b]*v[i][b]; d[c]=-2*v[i][a]*s; int e=err(S[c]+d[c]); E2+=e*e; }
    int dE=E2-E;
    if(dE<=0 || (double)(rnd()%1000000)/1e6 < exp(-dE/T)){
      v[i][a]=-v[i][a]; for(int c=0;c<R;c++){S[c]+=d[c];P[i][c]+=d[c];} E=E2;
      if(E<best){best=E;}
      if(E==0){
        printf("FOUND restart=%d it=%lld\n",restart,it);
        for(int k=0;k<4;k++){ for(int b=0;b<C;b++) putchar(v[k][b]>0?'+':'-'); putchar('\n'); }
        fflush(stdout); return 0;
      }
    }
  }
  printf("restart %d best %d final %d\n",restart,best,E); fflush(stdout);
  }
}
