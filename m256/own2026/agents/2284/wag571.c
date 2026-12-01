/* Generalized-birthday (Wagner, one level split on 5 classes) search for mod-256 GS on Z_571 with
   H of order 19 (31 cells, 15 constraint classes).  Single list L of N = 2^27 orbit words (cells 0,28,29,30
   fixed to +1), q_r = (PAF_r - 3)/4 mod 64; need q(a)+q(b)+q(c)+q(d) == 61 (mod 64) in all 15 classes.
   For random v in Z_64^5: L12 = pairs with K(a)+K(b)=v, L34 = pairs with K(c)+K(d)=61-v, then match the
   remaining 10 classes.  Prints the four Gray indices of a hit; the caller rechecks everything exactly.
   usage: wag571 z571_h19.bin seed maxsec */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#define LOGN 27
#define NW (1u<<LOGN)
static int c,R; static int *Nm,*Ms;
static uint32_t *K; static uint64_t *Rv; static uint32_t *boff; /* bucket offsets by fields 0,1 (4096) */
static uint64_t S[2];
static inline uint64_t rnd(void){uint64_t a=S[0],b=S[1];S[0]=b;a^=a<<23;S[1]=a^b^(a>>17)^(b>>26);return S[1]+b;}
static const uint64_t H6=0x820820820820820ULL; /* top bit of each 6-bit field, 10 fields */
static inline uint64_t add6(uint64_t x,uint64_t y){ return ((x&~H6)+(y&~H6))^((x^y)&H6); }
static inline uint64_t neg6(uint64_t x){ /* fieldwise (64 - x) mod 64 */ uint64_t ones=0x041041041041041ULL; return add6(x^0xFFFFFFFFFFFFFFFULL, ones); }
static uint64_t *L1,*L2,*TMP; static size_t n1,n2,cap;
static int findkey=0; static uint64_t want; static uint32_t fa,fb;
static void rsort(uint64_t *a,size_t n){ static size_t cnt[1<<15]; uint64_t *src=a,*dst=TMP; for(int sh=0;sh<60;sh+=15){ memset(cnt,0,sizeof cnt); for(size_t i=0;i<n;i++) cnt[(src[i]>>sh)&32767]++; size_t sum=0; for(int b=0;b<32768;b++){ size_t t=cnt[b]; cnt[b]=sum; sum+=t; } for(size_t i=0;i<n;i++) dst[cnt[(src[i]>>sh)&32767]++]=src[i]; uint64_t*t=src; src=dst; dst=t; } }
static uint32_t *htab; static uint32_t hsz;
static void pairs(const int v[5], uint64_t *out, size_t *nout){
  size_t n=0;
  for(int x0=0;x0<64;x0++) for(int x1=0;x1<64;x1++){
    int p=x0*64+x1; int y0=(v[0]-x0)&63, y1=(v[1]-x1)&63; int pp=y0*64+y1;
    uint32_t a0=boff[p],a1=boff[p+1], b0=boff[pp],b1=boff[pp+1];
    uint32_t nb=b1-b0; if(!nb||a1==a0) continue;
    uint32_t sz=1; while(sz<2*nb) sz<<=1; uint32_t msk=sz-1;
    for(uint32_t q=0;q<sz;q++) htab[q]=0xFFFFFFFFu;
    for(uint32_t j=b0;j<b1;j++){ uint32_t key=K[j]>>12; uint32_t h=(key*2654435761u)&msk; while(htab[h]!=0xFFFFFFFFu) h=(h+1)&msk; htab[h]=j; }
    for(uint32_t i=a0;i<a1;i++){
      uint32_t ka=K[i]>>12; /* fields 2,3,4 of a */
      uint32_t t=((uint32_t)((v[2]-(int)(ka&63))&63)) | ((uint32_t)((v[3]-(int)((ka>>6)&63))&63)<<6) | ((uint32_t)((v[4]-(int)((ka>>12)&63))&63)<<12);
      uint32_t h=(t*2654435761u)&msk;
      while(htab[h]!=0xFFFFFFFFu){ uint32_t j=htab[h]; if((K[j]>>12)==t){ uint64_t kk=add6(Rv[i],Rv[j]); if(findkey){ if(kk==want){fa=i;fb=j;} } else if(n<cap){ out[n++]=kk; } } h=(h+1)&msk; }
    }
  }
  *nout=n;
}
int main(int argc,char**argv){
  FILE*fp=fopen(argv[1],"rb"); int hd[2]; fread(hd,4,2,fp); c=hd[0];R=hd[1];
  Nm=malloc(sizeof(int)*R*c*c); fread(Nm,4,(size_t)R*c*c,fp); fclose(fp);
  Ms=malloc(sizeof(int)*R*c*c);
  for(int r=0;r<R;r++)for(int i=0;i<c;i++)for(int j=0;j<c;j++) Ms[(r*c+i)*c+j]=(i==j)?0:Nm[(r*c+i)*c+j]+Nm[(r*c+j)*c+i];
  uint64_t seed=strtoull(argv[2],0,10); double maxsec=atof(argv[3]); S[0]=seed*0x9E3779B97F4A7C15ULL+11; S[1]=seed^0xD1B54A32D192ED03ULL;
  for(int i=0;i<20;i++)rnd();
  /* enumerate words twice: pass 0 counts buckets (fields 0,1), pass 1 writes sorted */
  int s[64]; int P[32]; int G[32][16];
  boff=calloc(4097,4); uint32_t *pos=malloc(4*4096); uint32_t *gidx=NULL;
  clock_t t0=clock();
  for(int pass=0;pass<2;pass++){
    for(int i=0;i<c;i++) s[i]=1;
    for(int r=0;r<R;r++){ long p=0; for(int i=0;i<c;i++)for(int j=0;j<c;j++) p+=Nm[(r*c+i)*c+j]; P[r]=(int)p; }
    for(int i=0;i<c;i++) for(int r=0;r<R;r++){ int g=0; for(int j=0;j<c;j++) g+=Ms[(r*c+i)*c+j]*s[j]; G[i][r]=g; }
    if(pass==1){ for(int p=0;p<4096;p++) boff[p+1]+=boff[p]; memcpy(pos,boff,4*4096); K=malloc(4ull*NW); Rv=malloc(8ull*NW); gidx=malloc(4ull*NW); }
    for(uint32_t t=0;t<NW;t++){
      if(t){ int bit=__builtin_ctz(t); int i=bit+1; int sv=s[i];
        for(int r=0;r<R;r++) P[r]+=-2*sv*G[i][r];
        s[i]=-sv;
        for(int j=0;j<c;j++){ if(j==i) continue; for(int r=0;r<R;r++) G[j][r]+=Ms[(r*c+j)*c+i]*(-2*sv); } }
      uint32_t k=0;
      for(int r=0;r<5;r++) k|=(uint32_t)(((P[r]-3)>>2)&63)<<(6*r);
      if(pass==0){ boff[(k&4095)+1]++; continue; }
      uint64_t rv=0; for(int r=5;r<15;r++) rv|=(uint64_t)(((P[r]-3)>>2)&63)<<(6*(r-5));
      uint32_t q=pos[k&4095]++; K[q]=k; Rv[q]=rv; gidx[q]=t;
    }
    fprintf(stderr,"pass %d done %.0fs\n",pass,(double)(clock()-t0)/CLOCKS_PER_SEC);
  }
  free(pos);
  uint32_t mx=0; for(int p=0;p<4096;p++) if(boff[p+1]-boff[p]>mx) mx=boff[p+1]-boff[p];
  hsz=1; while(hsz<2*mx) hsz<<=1; htab=malloc(4ull*hsz);
  cap=(size_t)40000000; L1=malloc(8*cap); L2=malloc(8*cap); TMP=malloc(8*cap);
  uint64_t TR=0; for(int r=0;r<10;r++) TR|=(uint64_t)61<<(6*r);
  long it=0;
  while((double)(clock()-t0)/CLOCKS_PER_SEC<maxsec){
    int v[5],w[5]; { uint32_t x=rnd()%NW, y=rnd()%NW; for(int r=0;r<5;r++){ v[r]=(((K[x]>>(6*r))&63)+((K[y]>>(6*r))&63))&63; w[r]=(61-v[r])&63; } }
    pairs(v,L1,&n1); pairs(w,L2,&n2);
    for(size_t q=0;q<n2;q++) L2[q]=add6(TR,neg6(L2[q]))&0xFFFFFFFFFFFFFFFULL;
    for(size_t q=0;q<n1;q++) L1[q]&=0xFFFFFFFFFFFFFFFULL;
    rsort(L1,n1); rsort(L2,n2);
    size_t i=0,j=0; int hit=0;
    while(i<n1&&j<n2){ if(L1[i]<L2[j]) i++; else if(L1[i]>L2[j]) j++; else {
        uint64_t k1=L1[i]; uint64_t k2=add6(TR,neg6(k1))&0xFFFFFFFFFFFFFFFULL;
        findkey=1; want=k1; size_t dum; pairs(v,NULL,&dum); uint32_t A=fa,B=fb; want=k2; pairs(w,NULL,&dum); uint32_t C=fa,D=fb; findkey=0;
        printf("HIT %u %u %u %u\n",gidx[A],gidx[B],gidx[C],gidx[D]); fflush(stdout); hit=1; break; } }
    it++;
    if(it%16==0) fprintf(stderr,"it=%ld n1=%zu n2=%zu t=%.0fs\n",it,n1,n2,(double)(clock()-t0)/CLOCKS_PER_SEC);
    if(hit) return 0;
  }
  fprintf(stderr,"none after %ld iterations\n",it); return 1;
}
