// Simulated annealing: 4 words of length q, combined PAF = 0 mod 256 at all nonzero shifts.
// usage: gs_sa q seed T0 maxsweeps s0 s1 s2 s3  (word sums fixed; moves are +/- swaps); prints the 4 words as +/- strings on success.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t s[2];
static inline uint64_t rnd(void){uint64_t a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static inline double urand(void){return (rnd()>>11)*(1.0/9007199254740992.0);}
static inline int cr(int v){int r=((v%256)+256)%256; if(r>=128) r-=256; return r/4;} // in [-32,31]
int main(int argc,char**argv){
  int q=atoi(argv[1]); uint64_t seed=strtoull(argv[2],0,10); double T0=argc>3?atof(argv[3]):2.0;
  long maxsw=argc>4?atol(argv[4]):200000;
  s[0]=seed*0x9E3779B97F4A7C15ULL+1; s[1]=seed^0xD1B54A32D192ED03ULL; for(int i=0;i<20;i++)rnd();
  int h=(q-1)/2; int *w=malloc(4*q*sizeof(int)); int *S=calloc(h+1,sizeof(int)); int *d=malloc((h+1)*sizeof(int));
  int sums[4]; for(int k=0;k<4;k++) sums[k]=atoi(argv[5+k]);
  for(int k=0;k<4;k++){int neg=(q-sums[k])/2; for(int x=0;x<q;x++) w[k*q+x]=1; int c=0; while(c<neg){int x=rnd()%q; if(w[k*q+x]>0){w[k*q+x]=-1;c++;}}}
  for(int u=1;u<=h;u++){int t=0; for(int k=0;k<4;k++) for(int x=0;x<q;x++) t+=w[k*q+x]*w[k*q+(x+u)%q]; S[u]=t;}
  long cost=0; for(int u=1;u<=h;u++){int c=cr(S[u]); cost+=c*c;}
  long best=cost; double T=T0;
  for(long sw=0; sw<maxsw; sw++){
    for(int m=0;m<4*q;m++){
      int k=rnd()%4; int *wk=w+k*q; int x,y; do{x=rnd()%q;}while(wk[x]<0); do{y=rnd()%q;}while(wk[y]>0);
      long dc=0;
      for(int u=1;u<=h;u++){int xp=x+u; if(xp>=q)xp-=q; int xm=x-u; if(xm<0)xm+=q; d[u]=-2*wk[x]*(wk[xp]+wk[xm]);}
      wk[x]=-wk[x];
      for(int u=1;u<=h;u++){int yp=y+u; if(yp>=q)yp-=q; int ym=y-u; if(ym<0)ym+=q; d[u]+=-2*wk[y]*(wk[yp]+wk[ym]);
        if(d[u]){int a=cr(S[u]),b=cr(S[u]+d[u]); dc+=b*b-a*a;}}
      if(dc<=0 || urand()<exp(-dc/T)){ wk[y]=-wk[y]; for(int u=1;u<=h;u++) S[u]+=d[u]; cost+=dc;
        if(cost<best){best=cost;}
        if(cost==0){
          for(int u=1;u<=h;u++){int t=0; for(int kk=0;kk<4;kk++) for(int z=0;z<q;z++) t+=w[kk*q+z]*w[kk*q+(z+u)%q]; if(((t%256)+256)%256){fprintf(stderr,"BUG\n");return 2;}}
          printf("OK q=%d seed=%llu sweeps=%ld\n",q,(unsigned long long)seed,sw);
          for(int kk=0;kk<4;kk++){for(int z=0;z<q;z++) putchar(w[kk*q+z]>0?'+':'-'); putchar('\n');}
          return 0;}
      } else wk[x]=-wk[x];
    }
    T*=0.9995; if(T<0.3) T=0.3;
    if(sw%5000==0){fprintf(stderr,"q=%d sw=%ld T=%.3f cost=%ld best=%ld\n",q,sw,T,cost,best);}
  }
  printf("FAIL best=%ld\n",best); return 1;
}
