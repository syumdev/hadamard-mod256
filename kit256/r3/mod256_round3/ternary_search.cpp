#include <bits/stdc++.h>
using namespace std;
int p,e,h,g,k;int cnt[13],tb[12][13][13],base[12],a[13],r[4],val[12]; bool ok;
int dot(int x,int y){return x/2==y/2?((x^y)&1?-1:1):0;}
void rec(int i,int used){if(ok)return;if(i==k){long long s=0;for(int j=0;j<4;j++)s+=1LL*r[j]*r[j];if((s-p)%64)return;for(int t=0;t<h;t++)if(val[t]%64)return;cout<<p<<' '<<e<<' '<<g;for(int j=0;j<k;j++)cout<<' '<<a[j];cout<<endl;ok=true;return;}
 for(int x=0;x<2*used+(used<4);x++){a[i]=x;int d[12]={};for(int j=0;j<i;j++){int z=dot(x,a[j]);if(z)for(int t=0;t<h;t++)d[t]+=z*tb[t][i][j];}for(int t=0;t<h;t++)val[t]+=d[t];r[x/2]+=cnt[i]*(x%2?-1:1);rec(i+1,used+(x==2*used));r[x/2]-=cnt[i]*(x%2?-1:1);for(int t=0;t<h;t++)val[t]-=d[t];if(ok)return;}}
int main(){while(cin>>p>>e>>h>>g){k=e+1;for(int i=0;i<k;i++)cin>>cnt[i];for(int t=0;t<h;t++){base[t]=0;int m[13][13];for(int i=0;i<k;i++)for(int j=0;j<k;j++)cin>>m[i][j];for(int i=0;i<k;i++){base[t]+=m[i][i];for(int j=0;j<i;j++)tb[t][i][j]=m[i][j]+m[j][i];}val[t]=base[t];}fill(r,r+4,0);a[0]=0;r[0]=cnt[0];ok=false;rec(1,1);cerr<<p<<' '<<e<<' '<<ok<<endl;}}
