import json,numpy as np,sympy as sp
orders=json.load(open('prior_remaining_orders.json'))
qs=sorted({int(p) for n in orders if not sp.isprime(n//4) for p in sp.factorint(n//4)})
for q in qs:
 for e in [2,4,6,8,10]:
  if (q-1)%e:continue
  g=int(sp.primitive_root(q)); cats=np.zeros(q,dtype=int);x=1
  for j in range(q-1):cats[x]=1+j%e;x=x*g%q
  reps=[pow(g,j,q) for j in range(e if (q-1)//e%2==0 else e//2)]
  print(q,e,len(reps),g)
  print(*np.bincount(cats,minlength=e+1))
  for t in reps:
   a=np.bincount(cats*(e+1)+np.roll(cats,-t),minlength=(e+1)**2).reshape(e+1,e+1)
   print(*a.ravel())
