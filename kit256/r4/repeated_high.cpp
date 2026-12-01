#include<bits/stdc++.h>
using namespace std; using U=__uint128_t;
struct Hash{size_t operator()(U a)const{uint64_t x=a,y=a>>64; x^=y*0x9e3779b97f4a7c15ULL; x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}};
int main(){int p,e; while(cin>>p>>e){int k=e+1;vector<int>cnt(k);for(auto&x:cnt)cin>>x;int d;cin>>d;vector<vector<int>>tb(d,vector<int>(k*k));for(auto&t:tb)for(int&x:t)cin>>x;int z=1<<e;U low=0,high=0,tar=0;for(int t=0;t<d;t++){low|=U(63)<<(7*t);high|=U(64)<<(7*t);tar|=U((-p)&63)<<(7*t);} vector<U>cv(z);int r=0;vector<int>diff(d);int prev=0;for(int i=1;i<z;i++){int a=i^(i>>1),bit=__builtin_ctz(a^prev)+1;bool add=(a>>(bit-1))&1;int other=add?prev:a;int sg=add?1:-1;r+=sg*cnt[bit];for(int t=0;t<d;t++){int s=tb[t][bit*k+bit];for(int u=other;u;u&=u-1){int j=__builtin_ctz(u)+1;s+=tb[t][bit*k+j]+tb[t][j*k+bit];}diff[t]+=sg*s;cv[a]|=U((diff[t]-r)&63)<<(7*t);}prev=a;}
 vector<U>v;vector<int>mask;unordered_set<U,Hash>uniq;for(int i=0;i<z;i++)if(uniq.insert(cv[i]).second){v.push_back(cv[i]);mask.push_back(2*i);}int n=v.size();cerr<<p<<" e="<<e<<" d="<<d<<" unique="<<n<<endl; // deterministic sample of first 256 masks, all second masks

 unordered_map<U,int,Hash> index;index.reserve(n);for(int i=0;i<n;i++)index[v[i]]=i;
 bool ok=false;for(int i=0;i<n;i++){U x=(v[i]+v[i])&low; x=(x+v[i])&low;U need=((tar|high)-x)&low;auto it=index.find(need);if(it!=index.end()){cout<<p<<' '<<e<<' '<<mask[i]<<' '<<mask[i]<<' '<<mask[i]<<' '<<mask[it->second]<<endl;ok=true;break;}}
 if(!ok){auto canon=[&](U x){U best=x;for(int t=1;t<d;t++){x=(x<<7 & ((U(1)<<(7*d))-1)) | (x>>(7*(d-1)));if(x<best)best=x;}return best;};vector<int>reps;for(int i=0;i<n;i++)if(canon(v[i])==v[i])reps.push_back(i);mt19937 rng(256);shuffle(reps.begin(),reps.end(),rng);int cap=min((int)reps.size(),128);for(int a=0;a<cap&&!ok;a++){int i=reps[a];U t2=(v[i]+v[i])&low;for(int j=0;j<n;j++){U x=(t2+v[j])&low;U need=((tar|high)-x)&low;auto it=index.find(need);if(it!=index.end()){cout<<p<<' '<<e<<' '<<mask[i]<<' '<<mask[i]<<' '<<mask[j]<<' '<<mask[it->second]<<endl;ok=true;break;}}}}
 cerr<<p<<" result="<<ok<<endl;
 }}
