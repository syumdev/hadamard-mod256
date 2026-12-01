import numpy as np,sympy as sp,itertools as it,sys
def table(q,e):
 g=int(sp.primitive_root(q));c=np.zeros(q,dtype=np.int32);x=1
 for i in range(q-1):c[x]=i%e+1;x=x*g%q
 reps=[0]+[int(np.flatnonzero(c==i)[0]) for i in range(1,e+1)];C=np.array([np.bincount((e+1)*c+np.roll(c,-t),minlength=(e+1)**2).reshape(e+1,e+1) for t in reps],dtype=np.int32)
 return C,c,[int(c[-t%q]) for t in reps],g
for p in [1079,311,823,1335]:
 qs=list(sp.factorint(p));
 for es in it.product(*[sp.divisors(q-1) for q in qs]):
  k=int(np.prod(np.array(es)+1));
  if k>23 or k<5:continue
  Ts=[table(q,e) for q,e in zip(qs,es)];inds=list(it.product(*[range(e+1) for e in es]));neg=[inds.index(tuple(Ts[j][2][i] for j,i in enumerate(a))) for a in inds];reps=[i for i in range(1,k) if i<=neg[i]]
  if len(reps)>16:continue
  print(p,k-1);w=np.array([1]);
  for X,c,n,g in Ts:w=np.kron(w,np.bincount(c))
  print(*w);print(len(reps))
  for i in reps:
   T=np.array([[1]])
   for j,v in enumerate(inds[i]):T=np.kron(T,Ts[j][0][v])
   print(*T.ravel())
  print(p,k-1,qs,es,file=sys.stderr)
