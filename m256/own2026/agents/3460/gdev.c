// Group-developed amicable pair search: M = sum_g P_g (x) F_g, N = I_m (x) H2.
// F_e: +-1 entries, sigma(F_e)=F_e. F_g (g!=e): entries {0,+-2}, F_{g^-1} = sigma(F_g), sigma(X)=H X^T H/2.
// MM^T = D*I  <=>  for all u: sum_g F_g F_{u^-1 g}^T = D*[u=e] I.
// Input (stdin): m D, then m*m mult table (row a: a*b), then maxsol.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct { int a[4]; } Mat; // [a0 a1; a2 a3]
static int m, D, mul[64][64], inv_[64], e;
static Mat F[64]; static int setF[64];
static Mat sig(Mat X){ // H X^T H / 2
  int a=X.a[0],b=X.a[1],c=X.a[2],d=X.a[3]; // X^T = [a c; b d]
  // H X^T = [a+b, c+d; a-b, c-d]; (H X^T) H = [a+b+c+d, a+b-c-d; a-b+c-d, a-b-c+d]
  Mat r; r.a[0]=(a+b+c+d); r.a[1]=(a+b-c-d); r.a[2]=(a-b+c-d); r.a[3]=(a-b-c+d);
  for(int i=0;i<4;i++){ if(r.a[i]%2){r.a[0]=99;return r;} r.a[i]/=2;} return r; }
static int eq(Mat x, Mat y){ return !memcmp(x.a,y.a,sizeof x.a); }
static Mat optE[16], optP[81], optI[81]; static int nE,nP,nI;
static int reps[64], nr, isinv[64];
static long nsol=0, maxsol, leaves=0;
static int dsum[2]; // diag partial of sum F F^T
static void addFF(Mat x, int sgn){ dsum[0]+=sgn*(x.a[0]*x.a[0]+x.a[1]*x.a[1]); dsum[1]+=sgn*(x.a[2]*x.a[2]+x.a[3]*x.a[3]); }
static int check(void){
  for(int u=0;u<m;u++){ int s[4]={0,0,0,0};
    for(int g=0;g<m;g++){ int h=mul[inv_[u]][g]; Mat A=F[g],B=F[h];
      s[0]+=A.a[0]*B.a[0]+A.a[1]*B.a[1]; s[1]+=A.a[0]*B.a[2]+A.a[1]*B.a[3];
      s[2]+=A.a[2]*B.a[0]+A.a[3]*B.a[1]; s[3]+=A.a[2]*B.a[2]+A.a[3]*B.a[3]; }
    int w = (u==e)?D:0; if(s[0]!=w||s[3]!=w||s[1]||s[2]) return 0; }
  return 1; }
static void out(void){
  nsol++; printf("SOL");
  for(int g=0;g<m;g++) printf(" %d %d %d %d", F[g].a[0],F[g].a[1],F[g].a[2],F[g].a[3]); printf("\n"); fflush(stdout);
  if(nsol>=maxsol) exit(0); }
static void rec(int k){
  if(dsum[0]>D||dsum[1]>D) return;
  if(k==nr){ leaves++; if(dsum[0]!=D||dsum[1]!=D) return; if(check()) out(); return; }
  int g=reps[k];
  if(g==e){ for(int i=0;i<nE;i++){ F[g]=optE[i]; addFF(F[g],1); rec(k+1); addFF(F[g],-1);} return; }
  if(isinv[g]){ for(int i=0;i<nI;i++){ F[g]=optI[i]; addFF(F[g],1); rec(k+1); addFF(F[g],-1);} return; }
  int h=inv_[g];
  for(int i=0;i<nP;i++){ F[g]=optP[i]; F[h]=sig(optP[i]); addFF(F[g],1); addFF(F[h],1); rec(k+1); addFF(F[g],-1); addFF(F[h],-1);} }
int main(void){
  if(scanf("%d %d",&m,&D)!=2) return 1;
  for(int a=0;a<m;a++) for(int b=0;b<m;b++) scanf("%d",&mul[a][b]);
  scanf("%ld",&maxsol);
  for(int a=0;a<m;a++){ int ok=1; for(int b=0;b<m;b++) if(mul[a][b]!=b) ok=0; if(ok) e=a; }
  for(int a=0;a<m;a++) for(int b=0;b<m;b++) if(mul[a][b]==e) inv_[a]=b;
  // options
  for(int c=0;c<16;c++){ Mat x; for(int i=0;i<4;i++) x.a[i]=(c>>i&1)?-1:1; if(eq(sig(x),x)) optE[nE++]=x; }
  for(int c=0;c<81;c++){ Mat x; int cc=c; for(int i=0;i<4;i++){ x.a[i]=2*((cc%3)-1); cc/=3; }
    Mat y=sig(x); if(y.a[0]==99) continue; int ok=1; for(int i=0;i<4;i++) if(y.a[i]!=0&&y.a[i]!=2&&y.a[i]!=-2) ok=0; if(!ok) continue;
    optP[nP++]=x; if(eq(y,x)) optI[nI++]=x; }
  fprintf(stderr,"nE=%d nP=%d nI=%d\n",nE,nP,nI);
  int seen[64]={0};
  for(int g=0;g<m;g++){ if(seen[g]) continue; seen[g]=1; seen[inv_[g]]=1; reps[nr++]=g; isinv[g]=(inv_[g]==g); }
  rec(0);
  fprintf(stderr,"done leaves=%ld nsol=%ld\n",leaves,nsol); return 0; }
