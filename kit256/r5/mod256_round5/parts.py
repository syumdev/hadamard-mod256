import json,numpy as np,sympy as sp,pathlib,sys
p=pathlib.Path(__file__).parent
for n in json.load(open(p/'prior_remaining_orders.json')):
 q=n//4
 if not sp.isprime(q):continue
 for e in sp.divisors(q-1):
  if e not in list(map(int,sys.argv[1:])):continue
  g=int(sp.primitive_root(q));c=np.zeros(q,dtype=np.int32);a=1
  for i in range(q-1):c[a]=1+i%e;a=a*g%q
  d=e//2 if ((q-1)//e)%2 else e
  if d>16:continue
  print(q,e);print(*np.bincount(c,minlength=e+1));print(d)
  for j in range(d):print(*np.bincount((e+1)*c+np.roll(c,-pow(g,j,q)),minlength=(e+1)**2))
