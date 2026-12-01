import numpy as np, sympy as sp, itertools as it, json, pathlib
exec(open('patch_search_base.py').read().split('results={};patches=[]')[0])
left=[n for n in json.load(open('prior_remaining_orders.json')) if n not in (3820,10444,12692)]
from collections import defaultdict
res={}
for p in range(129,max(left)//4+1,128):
 targets=[(t,n,n-t*(p-1)) for n in left if n not in res for t in (4,8) if seed(n-t*(p-1))]
 if not targets:continue
 for a in sp.divisors(p):
  b=p//a
  if a<3 or a>b or not all(sp.isprime(x) or x in (9,25,27) for x in (a,b)):continue
  C=np.stack([np.kron(table(a,i),table(b,j)) for i,j in it.product(range(3),repeat=2)]);w=np.diag(C[0]);neg=[3*(0 if i==0 else 3-i if a%4==3 else i)+(0 if j==0 else 3-j if b%4==3 else j) for i,j in it.product(range(3),repeat=2)]
  D={}
  for m in range(512):
   if any((m>>i&1)!=(m>>neg[i]&1) for i in range(9)):continue
   v=1-2*((m>>np.arange(9))&1);r=int(v@w)%256
   if r not in (1,129):continue
   sig=tuple(int(x) for x in ((v@C@v)[1:]-p)//4%64);D.setdefault((r//128,sig),m)
  A=list(D);print('catalog',p,a,b,len(A),flush=True)
  for t,n,s in targets:
   if n in res:continue
   target=(t-n-t*p)//4%64;h=t//2
   if len(A)>100:continue
   Q={}
   for ix in it.combinations_with_replacement(range(len(A)),h):
    parity=sum(A[i][0] for i in ix)%2;sig=tuple(sum(A[i][1][j] for i in ix)%64 for j in range(8));Q.setdefault((parity,sig),ix)
   for (par,sig),ix in Q.items():
    need=(par,tuple((target-x)%64 for x in sig))
    if need not in Q:continue
    idx=ix+Q[need];rec=dict(N=n,s=s,seed=seed(s),t=t,p=p,a=a,b=b,masks=[D[A[i]] for i in idx],row_sums=[1+128*A[i][0] for i in idx]);res[n]=rec;print('FOUND',rec,flush=True);break
json.dump(res,open('oct_candidates.json','w'),indent=2)
