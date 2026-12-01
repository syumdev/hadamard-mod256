import json,numpy as np,sympy as sp,sys
orders=json.load(open('prior_remaining_orders.json'))
qs=sorted({int(p) for n in orders if not sp.isprime(n//4) for p in sp.factorint(n//4)})
for q in qs:
 for e in sp.divisors(q-1):
  if e>int(sys.argv[1]) or e<1:continue
  if len(sys.argv)>2 and (q-1)//e%2:continue
  g=int(sp.primitive_root(q)); cats=np.zeros(q,dtype=int);x=1
  for j in range(q-1):cats[x]=1+j%e;x=x*g%q
  reps=[pow(g,j,q) for j in range(e)]
  print(q,e+1,f'{q}:{e}:{g}')
  print(*np.bincount(cats,minlength=e+1))
  for t in reps:print(*np.bincount(cats*(e+1)+np.roll(cats,-t),minlength=(e+1)**2))
