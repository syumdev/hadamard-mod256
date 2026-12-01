#include<bits/stdc++.h>
using namespace std;using U=uint64_t;constexpr U MASK=0x3f3f3f3f3f3f3f3fULL,BASE=0x4040404040404040ULL;
struct V{U x=0,y=0,z=0;bool operator==(V const&v)const{return x==v.x&&y==v.y&&z==v.z;}};struct VH{size_t operator()(V const&a)const{return (a.x*0x9e3779b97f4a7c15ULL)^(a.y*0xc2b2ae3d27d4eb4fULL)^(a.z*0x165667b19e3779f9ULL);}};
V vplus(V a,V b){return {(a.x+b.x)&MASK,(a.y+b.y)&MASK,(a.z+b.z)&MASK};}V sub(V a,V b){return {(BASE+a.x-b.x)&MASK,(BASE+a.y-b.y)&MASK,(BASE+a.z-b.z)&MASK};}
struct R{uint32_t mask;V c;array<int,4>r;};
int main(){int m,k;string desc;while(cin>>m>>k>>desc){vector<int>cnt(k),tar(k-1);for(auto&x:cnt)cin>>x;for(auto&x:tar)cin>>x;vector<vector<int>>t(k-1,vector<int>(k*k));for(auto&v:t)for(auto&x:v)cin>>x;if(k>20)continue;
 vector<vector<int>>T;vector<int>targets;set<vector<int>>seen;for(int i=0;i<k-1;i++){auto&v=t[i];vector<int>w;for(int j=0;j<k;j++)for(int h=j+1;h<k;h++)w.push_back(v[j*k+h]+v[h*k+j]);if(seen.insert(w).second){T.push_back(w);targets.push_back(tar[i]);}}int l=T.size();
 vector<R>A;set<tuple<U,U,U,array<int,4>>> uniq;for(uint32_t mask=0;mask<(1u<<k);mask+=2){array<int,4>r{};for(int j=0;j<k;j++)r[j/(k/4)]+=((mask>>j&1)?-1:1)*cnt[j];V v{};for(int i=0;i<l;i++){int s=0,p=0;for(int j=0;j<k;j++)for(int h=j+1;h<k;h++,p++)if((mask>>j^mask>>h)&1)s+=T[i][p];U a=((-2*s)&255)/4;if(i<8)v.x|=a<<(8*i);else if(i<16)v.y|=a<<(8*(i-8));else v.z|=a<<(8*(i-16));}if(uniq.insert({v.x,v.y,v.z,r}).second)A.push_back({mask,v,r});}
 cerr<<m<<' '<<desc<<' '<<k<<' '<<l<<' '<<A.size()<<endl;
 if(A.size()>6000)continue;V target{};for(int i=0;i<l;i++){U x=targets[i];if(i<8)target.x|=x<<(8*i);else if(i<16)target.y|=x<<(8*(i-8));else target.z|=x<<(8*(i-16));}
 unordered_map<V,vector<uint32_t>,VH>mp;mp.reserve(min<size_t>(A.size()*(A.size()+1)/2,4000000));for(int i=0;i<(int)A.size();i++)for(int j=i;j<(int)A.size();j++)mp[vplus(A[i].c,A[j].c)].push_back((i<<16)|j);
 int matches=0;set<array<array<int,4>,4>> signatures;for(int i=0;i<(int)A.size();i++)for(int j=i;j<(int)A.size();j++){auto it=mp.find(sub(target,vplus(A[i].c,A[j].c)));if(it==mp.end())continue;for(auto ij:it->second){int c=ij>>16,d=ij&65535;if(c<j)continue;array<array<int,4>,4>r{A[i].r,A[j].r,A[c].r,A[d].r};for(auto&v:r){for(int&x:v)x=(x+128)%256-128;auto u=v;for(int&x:u)x=-x;if(u<v)v=u;}sort(r.begin(),r.end());if(!signatures.insert(r).second)continue;cout<<m<<' '<<desc<<' '<<A[i].mask<<' '<<A[j].mask<<' '<<A[c].mask<<' '<<A[d].mask<<'\n';if(++matches>=100000)goto done;}}
 done:cerr<<"matches "<<matches<<endl;
 }}
