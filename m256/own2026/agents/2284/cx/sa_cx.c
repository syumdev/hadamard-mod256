/* SA for the t=12 Gaussian coefficient pair (M,N) of the Round-11-type complex inflation (2284):
   M M* = 14 I, N N* = 8 I, M N* + N M* = 0, and the same for columns (M*M, N*N, M*N + N*M).
   Support per row: diagonal (M_ii = i - z_i), 2 F positions (M = s + i f, s,f = +-1), 1 zero, 8 lex
   positions (M real +-1, N unit in {1,i,-1,-i}).  Zeros: matching {2k,2k+1}; F: symmetric 2-regular
   graph given by a seed-dependent random choice; real parts of M symmetric off the diagonal.
   usage: sa_cx seed steps Fkind(0=c4,1=random)   prints solution as JSON on success */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <string.h>
#define T 12
static uint64_t s[2];
static inline uint64_t rnd(void){uint64_t a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static inline double urand(void){return (rnd()>>11)*(1.0/9007199254740992.0);}
int typ[T][T]; /* 0 zero,1 diag,2 F,3 lex */
int Mr[T][T],Mi[T][T],Nr[T][T],Ni[T][T];
long cost(void){
  long c=0;
  for(int a=0;a<T;a++)for(int b=0;b<T;b++){
    long mr=0,mi=0,nr=0,ni=0,xr=0,xi=0, cmr=0,cmi=0,cnr=0,cni=0,cxr=0,cxi=0;
    for(int k=0;k<T;k++){
      /* rows: (M M*)_ab = sum_k M_ak conj(M_bk) */
      mr+=Mr[a][k]*Mr[b][k]+Mi[a][k]*Mi[b][k]; mi+=Mi[a][k]*Mr[b][k]-Mr[a][k]*Mi[b][k];
      nr+=Nr[a][k]*Nr[b][k]+Ni[a][k]*Ni[b][k]; ni+=Ni[a][k]*Nr[b][k]-Nr[a][k]*Ni[b][k];
      /* M N* + N M* */
      xr+=Mr[a][k]*Nr[b][k]+Mi[a][k]*Ni[b][k] + Nr[a][k]*Mr[b][k]+Ni[a][k]*Mi[b][k];
      xi+=Mi[a][k]*Nr[b][k]-Mr[a][k]*Ni[b][k] + Ni[a][k]*Mr[b][k]-Nr[a][k]*Mi[b][k];
      /* columns: (M* M)_ab = sum_k conj(M_ka) M_kb */
      cmr+=Mr[k][a]*Mr[k][b]+Mi[k][a]*Mi[k][b]; cmi+=Mr[k][a]*Mi[k][b]-Mi[k][a]*Mr[k][b];
      cnr+=Nr[k][a]*Nr[k][b]+Ni[k][a]*Ni[k][b]; cni+=Nr[k][a]*Ni[k][b]-Ni[k][a]*Nr[k][b];
      cxr+=Mr[k][a]*Nr[k][b]+Mi[k][a]*Ni[k][b] + Nr[k][a]*Mr[k][b]+Ni[k][a]*Mi[k][b];
      cxi+=Mr[k][a]*Ni[k][b]-Mi[k][a]*Nr[k][b] + Nr[k][a]*Mi[k][b]-Ni[k][a]*Mr[k][b];
    }
    if(a==b){mr-=14;nr-=8;cmr-=14;cnr-=8;}
    c+=mr*mr+mi*mi+nr*nr+ni*ni+xr*xr+xi*xi+cmr*cmr+cmi*cmi+cnr*cnr+cni*cni+cxr*cxr+cxi*cxi;
  }
  return c;
}
int main(int argc,char**argv){
  uint64_t seed=strtoull(argv[1],0,10); long steps=atol(argv[2]); int fk=argc>3?atoi(argv[3]):1;
  s[0]=seed*0x9E3779B97F4A7C15ULL+7; s[1]=seed^0xD1B54A32D192ED03ULL; for(int i=0;i<20;i++)rnd();
  memset(typ,0,sizeof typ);
  for(int i=0;i<T;i++)typ[i][i]=1;
  /* zeros: matching 2k,2k+1 */
  /* F graph: symmetric 2-regular avoiding diagonal and matching */
  for(;;){
    int F[T][T]; memset(F,0,sizeof F); int deg[T]; memset(deg,0,sizeof deg); int ok=1;
    if(fk==0){ for(int b=0;b<3;b++){int a0=4*b,a1=4*b+1,c0=4*b+2,c1=4*b+3; int E[4][2]={{a0,c0},{c0,a1},{a1,c1},{c1,a0}}; for(int e=0;e<4;e++){F[E[e][0]][E[e][1]]=F[E[e][1]][E[e][0]]=1;}} }
    else { int perm[T]; for(int i=0;i<T;i++)perm[i]=i; for(int i=T-1;i>0;i--){int j=rnd()%(i+1);int x=perm[i];perm[i]=perm[j];perm[j]=x;}
      for(int k=0;k<T;k++){int a=perm[k],b=perm[(k+1)%T]; if((a^1)==b){ok=0;break;} F[a][b]=F[b][a]=1;} }
    if(!ok)continue;
    for(int i=0;i<T;i++)for(int j=0;j<T;j++){ if(i==j)continue; if((i^1)==j)typ[i][j]=0; else if(F[i][j])typ[i][j]=2; else typ[i][j]=3; }
    break;
  }
  int sg[2]={1,-1};
  for(int i=0;i<T;i++)for(int j=0;j<T;j++){Mr[i][j]=Mi[i][j]=Nr[i][j]=Ni[i][j]=0;}
  for(int i=0;i<T;i++){Mi[i][i]=1;Mr[i][i]=sg[rnd()&1];}
  for(int i=0;i<T;i++)for(int j=i+1;j<T;j++){
    int r=sg[rnd()&1];
    if(typ[i][j]==2){Mr[i][j]=Mr[j][i]=r;Mi[i][j]=sg[rnd()&1];Mi[j][i]=sg[rnd()&1];}
    if(typ[i][j]==3){Mr[i][j]=Mr[j][i]=r; int u=rnd()&3; Nr[i][j]=(u==0)-(u==2); Ni[i][j]=(u==1)-(u==3); u=rnd()&3; Nr[j][i]=(u==0)-(u==2); Ni[j][i]=(u==1)-(u==3);}
  }
  long cur=cost(),best=cur; double Tm=20.0;
  for(long st=0;st<steps;st++){
    int i=rnd()%T,j=rnd()%T; int mv=rnd()%3; int sv[8];
    sv[0]=Mr[i][j];sv[1]=Mr[j][i];sv[2]=Mi[i][j];sv[3]=Nr[i][j];sv[4]=Ni[i][j];
    if(i==j){ Mr[i][i]=-Mr[i][i]; }
    else if(typ[i][j]==0) continue;
    else if(typ[i][j]==2){ if(mv==0){Mr[i][j]=-Mr[i][j];Mr[j][i]=-Mr[j][i];} else Mi[i][j]=-Mi[i][j]; }
    else { if(mv==0){Mr[i][j]=-Mr[i][j];Mr[j][i]=-Mr[j][i];} else {int u=rnd()%3+1; int r=Nr[i][j],m=Ni[i][j]; for(int q=0;q<u;q++){int t2=r; r=-m; m=t2;} Nr[i][j]=r;Ni[i][j]=m;} }
    long c=cost();
    if(c<=cur || urand()<exp((cur-c)/Tm)) cur=c;
    else {Mr[i][j]=sv[0];Mr[j][i]=sv[1];Mi[i][j]=sv[2];Nr[i][j]=sv[3];Ni[i][j]=sv[4];}
    if(cur<best)best=cur;
    Tm*=0.9999995; if(Tm<0.5)Tm=0.5;
    if(cur==0){
      printf("{\"seed\":%llu,\"typ\":[",(unsigned long long)seed);
      for(int a=0;a<T;a++){printf("[");for(int b=0;b<T;b++)printf("%d%s",typ[a][b],b<T-1?",":"");printf("]%s",a<T-1?",":"");}
      printf("],\"M\":[");
      for(int a=0;a<T;a++){printf("[");for(int b=0;b<T;b++)printf("[%d,%d]%s",Mr[a][b],Mi[a][b],b<T-1?",":"");printf("]%s",a<T-1?",":"");}
      printf("],\"N\":[");
      for(int a=0;a<T;a++){printf("[");for(int b=0;b<T;b++)printf("[%d,%d]%s",Nr[a][b],Ni[a][b],b<T-1?",":"");printf("]%s",a<T-1?",":"");}
      printf("]}\n"); return 0;
    }
    if(st%5000000==0){fprintf(stderr,"st=%ld cur=%ld best=%ld T=%.2f\n",st,cur,best,Tm);}
  }
  fprintf(stderr,"fail best=%ld\n",best); return 1;
}
