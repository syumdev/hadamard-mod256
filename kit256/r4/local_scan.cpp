#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){int m,k;string desc; int limit=atoi(argv[1]);int count=0;while(cin>>m>>k>>desc){vector<int> cnt(k);for(int&x:cnt)cin>>x;vector<vector<int>>tabs(k-1,vector<int>(k*k));for(auto&t:tabs)for(int&x:t)cin>>x;if(k>10)continue;int z=1<<(k-1);vector<int> sums(z);vector<vector<int>> cor(z,vector<int>(k-1));for(int a=0;a<z;a++){int mask=a*2;for(int i=0;i<k;i++)sums[a]+=cnt[i]*((mask>>i&1)?-1:1);for(int t=0;t<k-1;t++){int v=0;for(int i=0;i<k;i++)for(int j=0;j<k;j++)v+=tabs[t][i*k+j]*(((mask>>i^mask>>j)&1)?-1:1);cor[a][t]=v&255;}}
 unordered_map<uint64_t,vector<pair<int,int>>> map; auto key=[&](int a,int b,int sign){uint64_t h=0;for(int t=1;t<k-1;t++)h|=uint64_t((sign*(cor[a][t]+cor[b][t]-cor[a][0]-cor[b][0])&255)/4)<<(6*(t-1));return h;};
 for(int a=0;a<z;a++)for(int b=a;b<z;b++)map[key(a,b,1)].push_back({a,b});
 set<array<int,6>> seen;
 for(int a=0;a<z;a++)for(int b=a;b<z;b++){auto it=map.find(key(a,b,-1));if(it==map.end())continue;for(auto [c,d]:it->second){if(c<b)continue;int n=(4*m-cor[a][0]-cor[b][0]-cor[c][0]-cor[d][0])&255;if(n%8!=4)continue;if(limit&&n!=limit)continue;int ids[]={a,b,c,d}; array<int,6> ky={n,0,0,0,0,0};for(int i=0;i<4;i++)ky[i+2]=min(sums[ids[i]]&255,(-sums[ids[i]])&255);sort(ky.begin()+2,ky.end());if(!seen.insert(ky).second)continue;cout<<m<<' '<<desc<<' '<<n;for(int i:ids)cout<<' '<<2*i;for(int i:ids)cout<<' '<<sums[i];cout<<'\n';
 }} if(++count%100==0)cerr<<count<<" m="<<m<<"\n";
 }}
