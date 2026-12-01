#include <bits/stdc++.h>
using namespace std;
struct Row{array<int,7>u,v;};
vector<Row> R[7]; using Bits=vector<uint64_t>; vector<Bits> adj[7][7];
int t[7],K[7][7],chosen[7];uint64_t nodes=0;
bool dfs(int done,vector<Bits> &dom){if(done==127)return true;int i=-1,best=INT_MAX;
 for(int j=0;j<7;j++)if(!(done>>j&1)){int n=0;for(auto x:dom[j])n+=__builtin_popcountll(x);if(!n)return false;if(n<best)best=n,i=j;}
 for(int w=0;w<(int)dom[i].size();w++)for(uint64_t bits=dom[i][w];bits;bits&=bits-1){int a=w*64+__builtin_ctzll(bits);++nodes;vector<Bits> d=dom;bool ok=true;
  for(int j=0;j<7;j++)if(j!=i&&!(done>>j&1)){bool any=false;for(int z=0;z<(int)d[j].size();z++){d[j][z]&=adj[i][j][a][z];any|=d[j][z]!=0;}if(!any){ok=false;break;}}
  if(ok){chosen[i]=a;if(dfs(done|1<<i,d))return true;}}
 return false;}
int main(int argc,char**argv){int types=argc>1?atoi(argv[1]):7;
 for(int k=0;k<3;k++){int j=2*k;if(types>>k&1){t[j]=28;t[j+1]=30;K[j][j]=2;}else{t[j]=t[j+1]=29;K[j][j]=K[j][j+1]=K[j+1][j]=1;K[j+1][j+1]=-1;}}t[6]=1;
 for(int i=0;i<7;i++){int l=i<6?i/2*2:6,r=i<6?l+2:6;int v=7-(r-l)+7;
  for(int mask=0;mask<(1<<v);mask++){Row z;int k=0;for(int j=0;j<7;j++)z.u[j]=(j>=l&&j<r)?0:((mask>>k++&1)?-1:1);for(int j=0;j<7;j++)z.v[j]=(mask>>k++&1)?-1:1;
   if(i==6&&z.u[6]!=1)continue; // fix singleton diagonal sign in this restricted architecture
   // second skew term on diagonal automatically zero.
   int d=0;for(int j=0;j<7;j++)d+=t[j]*(z.u[j]*z.u[j]+3*z.v[j]*z.v[j])-2*K[i][j]*z.u[j];
   if((d-(i<6?2:60))&127){cerr<<"bad diagonal";return 2;}R[i].push_back(z);}
  cout<<"row "<<i<<" candidates "<<R[i].size()<<endl;}
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){
  int n=R[i].size(),m=R[j].size();adj[i][j].assign(n,Bits((m+63)/64));adj[j][i].assign(m,Bits((n+63)/64));long long cnt=0;
  for(int a=0;a<n;a++)for(int b=0;b<m;b++){auto &u=R[i][a];auto &v=R[j][b];int s=0,k=0;for(int p=0;p<7;p++){s+=t[p]*(u.u[p]*v.u[p]+3*u.v[p]*v.v[p])-K[i][p]*v.u[p]-u.u[p]*K[j][p];k+=t[p]*(u.v[p]*v.u[p]-u.u[p]*v.v[p])+K[i][p]*v.v[p]-u.v[p]*K[j][p];}if((s&127)||(k&127))continue;adj[i][j][a][b/64]|=1ull<<(b%64);adj[j][i][b][a/64]|=1ull<<(a%64);cnt++;}
  cout<<i<<" "<<j<<" pairs "<<cnt<<endl;if(!cnt){cout<<"UNSAT pair"<<endl;return 0;}}
 vector<Bits> dom;for(int i=0;i<7;i++)dom.push_back(Bits(R[i].size()/64,~0ull));
 bool ok=dfs(0,dom);cout<<"nodes "<<nodes<<" "<<(ok?"SAT":"UNSAT")<<endl;
 if(ok){for(int i=0;i<7;i++){for(auto x:R[i][chosen[i]].u)cout<<x<<" ";for(auto x:R[i][chosen[i]].v)cout<<x<<" ";cout<<endl;}}
}
