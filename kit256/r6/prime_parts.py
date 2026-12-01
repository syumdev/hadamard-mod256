import numpy as np,sympy as sp,pathlib,json
P=pathlib.Path(__file__).parent; orders=json.load(open(P/'prior_remaining_orders.json')); old=json.load(open(P/'patch_candidates.json')); c=json.load(open(P/'closure_certificates.json'));left=[n for n in orders if str(n) not in old and str(n) not in c]
for p in range(129,max(left)//4+1,128):
 if not sp.isprime(p):continue
 for e in [4,8,12,16,20]:
  if (p-1)%e:continue
  g=int(sp.primitive_root(p));c=np.zeros(p,dtype=np.int64);x=1
  for i in range(p-1):c[x]=i%e+1;x=x*g%p
  d=e//2 if (p-1)//e%2 else e
  if d>16:continue
  targets=sorted(set(n%256 for n in left if n>4*(p-1)))
  if not targets:continue
  for n in targets:
   print(p,e,n);print(*np.bincount(c,minlength=e+1));print(d)
   for j in range(d):print(*np.bincount((e+1)*c+np.roll(c,-pow(g,j,p)),minlength=(e+1)**2))
