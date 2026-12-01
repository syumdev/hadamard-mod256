#include<bits/stdc++.h>
using namespace std;using U=uint64_t;constexpr U MASK=0x3f3f3f3f3f3f3f3fULL,BASE=0x4040404040404040ULL;
struct V{U x=0,y=0,z=0;bool operator==(V const&v)const{return x==v.x&&y==v.y&&z==v.z;}};struct VH{size_t operator()(V const&a)const{return (a.x*0x9e3779b97f4a7c15ULL)^(a.y*0xc2b2ae3d27d4eb4fULL)^(a.z*0x165667b19e3779f9ULL);}};
V vplus(V a,V b){return {(a.x+b.x)&MASK,(a.y+b.y)&MASK,(a.z+b.z)&MASK};}V sub(V a,V b){return {(BASE+a.x-b.x)&MASK,(BASE+a.y-b.y)&MASK,(BASE+a.z-b.z)&MASK};}
struct R{uint32_t mask;V c;};
int main(int argc,char**argv){int maxk=atoi(argv[1]);int m,k;string desc;set<int>solved;while(cin>>m>>k>>desc){vector<int>cnt(k);for(auto&x:cnt)cin>>x;vector<vector<int>>t(k-1,vector<int>(k*k));for(auto&v:t)for(auto&x:v)cin>>x;if(k>maxk||solved.count(m))continue; // collapse duplicate shift constraints (symmetrized cross entries)
 vector<vector<int>>T;set<vector<int>>seen;for(auto&v:t){vector<int>w;for(int j=0;j<k;j++)for(int h=j+1;h<k;h++)w.push_back(v[j*k+h]+v[h*k+j]);if(seen.insert(w).second)T.push_back(w);}int l=T.size();
 vector<R>A,B;unordered_set<V,VH>sa,sb;for(uint32_t mask=0;mask<(1u<<k);mask+=2){int r=m;for(int j=0;j<k;j++)if(mask>>j&1)r-=2*cnt[j];r&=255;if(r!=0&&r!=2&&r!=254)continue;V v{};for(int i=0;i<l;i++){int s=0,p=0;for(int j=0;j<k;j++)for(int h=j+1;h<k;h++,p++)if((mask>>j^mask>>h)&1)s+=T[i][p];U a=((-2*s)&255)/4;if(i<8)v.x|=a<<(8*i);else if(i<16)v.y|=a<<(8*(i-8));else v.z|=a<<(8*(i-16));}if(r==0){if(sa.insert(v).second)A.push_back({mask,v});}else if(sb.insert(v).second)B.push_back({r==2?mask:mask^((1u<<k)-1),v});}
 if(A.empty()||B.empty())continue;cerr<<m<<' '<<desc<<' '<<k<<' '<<l<<' '<<A.size()<<' '<<B.size()<<endl;
 if(A.size()>6000)continue; V target{};for(int i=0;i<l;i++){U x=(-m-1)&63;if(i<8)target.x|=x<<(8*i);else if(i<16)target.y|=x<<(8*(i-8));else target.z|=x<<(8*(i-16));}
 unordered_map<V,uint32_t,VH> mp;mp.reserve(min<size_t>(A.size()*(A.size()+1)/2,4000000));bool ok=false;for(int i=0;i<(int)A.size();i++)for(int j=i;j<(int)A.size();j++)mp.emplace(vplus(A[i].c,A[j].c),(i<<16)|j);
 for(auto b:B){V need=sub(target,b.c);for(auto a:A){auto it=mp.find(sub(need,a.c));if(it!=mp.end()){cout<<4*(m+1)<<' '<<desc<<' '<<b.mask<<' '<<a.mask<<' '<<A[it->second>>16].mask<<' '<<A[it->second&65535].mask<<endl;solved.insert(m);ok=true;break;}}if(ok)break;}
 }}
