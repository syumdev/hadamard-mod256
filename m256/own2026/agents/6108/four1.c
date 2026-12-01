/* Exhaustive 4-sum over ONE list of vectors (values mod 256): find a<=b, c<=d with
   V[a]+V[b]+V[c]+V[d] == T (mod 256) in every coordinate.  Bucketed by first coordinate.
   input file: int32 nv, k, T, then nv*k int32.  Prints up to MAXSOL solutions "a b c d". */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct { uint64_t h1, h2; int a, b; } P;
static int nv, k, T; static int *V;
static int cmp(const void*x,const void*y){const P*p=x,*q=y; if(p->h1!=q->h1) return p->h1<q->h1?-1:1; if(p->h2!=q->h2) return p->h2<q->h2?-1:1; return 0;}
static void key(const int*s, uint64_t*h1, uint64_t*h2){ uint64_t a=0,b=0; for(int i=1;i<k;i++){ if(i<=8) a=(a<<8)|(uint64_t)s[i]; else b=(b<<8)|(uint64_t)s[i]; } *h1=a;*h2=b; }
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"rb"); int maxsol=argc>2?atoi(argv[2]):5;
  fread(&nv,4,1,f); fread(&k,4,1,f); fread(&T,4,1,f); V=malloc(sizeof(int)*nv*k); fread(V,4,(size_t)nv*k,f); fclose(f);
  if(k>17){fprintf(stderr,"k too big\n");return 1;}
  for(int i=0;i<nv*k;i++) V[i]=((V[i]%256)+256)%256;
  /* group by first coord */
  int *cnt=calloc(256,sizeof(int)), *start=calloc(257,sizeof(int)), *ord=malloc(sizeof(int)*nv);
  for(int i=0;i<nv;i++) cnt[V[i*k]]++;
  for(int v=0;v<256;v++) start[v+1]=start[v]+cnt[v];
  int *pos=calloc(256,sizeof(int)); for(int i=0;i<nv;i++){int v=V[i*k]; ord[start[v]+pos[v]++]=i;}
  int nsol=0; long long tot=0;
  int s[32];
  for(int b=0;b<256;b++){
    int b2=((T-b)%256+256)%256; if(b2<b) continue;
    /* left pairs with first-sum b, right pairs with first-sum b2 */
    P *L[2]; long long nL[2]={0,0};
    for(int side=0;side<2;side++){
      int bb= side?b2:b; long long n=0;
      for(int v=0;v<256;v++){int w=((bb-v)%256+256)%256; if(w<v) continue; n+= (w==v)? (long long)cnt[v]*(cnt[v]+1)/2 : (long long)cnt[v]*cnt[w];}
      L[side]=malloc(sizeof(P)*(n+1)); nL[side]=0;
      for(int v=0;v<256;v++){int w=((bb-v)%256+256)%256; if(w<v) continue;
        for(int x=start[v];x<start[v+1];x++){ int a=ord[x]; int y0 = (w==v)? x : start[w];
          for(int y=y0;y<start[w+1];y++){ int c=ord[y];
            for(int i=0;i<k;i++){ int t=V[a*k+i]+V[c*k+i]; if(side) t=T-t; s[i]=((t%256)+256)%256; }
            P*p=&L[side][nL[side]++]; key(s,&p->h1,&p->h2); p->a=a; p->b=c; }}}
      if(b==b2 && side==0){ L[1]=NULL; break; }
    }
    if(b==b2){ /* right = T - left on same list: build right keys from same pairs */
      L[1]=malloc(sizeof(P)*(nL[0]+1)); nL[1]=nL[0];
      for(long long q=0;q<nL[0];q++){ int a=L[0][q].a,c=L[0][q].b; for(int i=0;i<k;i++){int t=T-V[a*k+i]-V[c*k+i]; s[i]=((t%256)+256)%256;} key(s,&L[1][q].h1,&L[1][q].h2); L[1][q].a=a; L[1][q].b=c; }
    }
    tot+=nL[0]+nL[1];
    qsort(L[0],nL[0],sizeof(P),cmp);
    for(long long q=0;q<nL[1];q++){
      P*hit=bsearch(&L[1][q],L[0],nL[0],sizeof(P),cmp);
      if(hit){ int a=hit->a,bq=hit->b,c=L[1][q].a,d=L[1][q].b; int ok=1;
        for(int i=0;i<k;i++) if(((V[a*k+i]+V[bq*k+i]+V[c*k+i]+V[d*k+i]-T)%256+256)%256) ok=0;
        if(ok){ printf("%d %d %d %d\n",a,bq,c,d); fflush(stdout); if(++nsol>=maxsol) return 0; } }
    }
    free(L[0]); free(L[1]);
  }
  fprintf(stderr,"done pairs=%lld sols=%d\n",tot,nsol); return 0;
}
