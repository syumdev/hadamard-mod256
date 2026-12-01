import numpy as np,itertools as it,sympy as sp,json,pathlib
exec(open('patch_search_base.py').read().split('results={};patches=[]')[0])
left=json.load(open('prior_remaining_orders.json')); found={}
for p in range(257,max(left),256):
 for a in sp.divisors(p):
  b=p//a
  if a<3 or a>b or not power(a) or not power(b):continue
  D=catalogs(a,b,128)
  for (r,s),m in D.items():
   if r!=1 or len(set(s))!=1:continue
   res=(1-int(s[0]))%256
   for N in left:
    if N%256==res and seed(N-p+1):found[N]=dict(N=N,s=N-p+1,seed=seed(N-p+1),p=p,a=a,b=b,t=1,residue=res,masks=[m],r=1);print(found[N])
print('found',len(found));json.dump(found,open('rank1.json','w'),indent=2)
