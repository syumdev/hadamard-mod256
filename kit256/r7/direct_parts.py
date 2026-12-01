import numpy as np,sympy as sp,itertools as it,json
exec(open('search_refined.py').read().split('for p in range(129')[0])
L=[n//4 for n in left]+[613,1659,2035]
for p in L:
 fac=sp.factorint(p)
 if len(fac)==1:
  if not sp.isprime(p):continue
  for e in sp.divisors(p-1):
   if e<8 or e>22:continue
   X,c,neg,g=table(p,e);reps=[i for i in range(1,e+1) if i<=neg[i]]
   if len(reps)>16:continue
   print(p,e);print(*np.bincount(c));print(len(reps))
   for i in reps:print(*X[i].ravel())
 if len(fac)!=2 or max(fac.values())!=1:continue
 a,b=sorted(fac)
 for e,f in it.product(sp.divisors(a-1),sp.divisors(b-1)):
  k=(e+1)*(f+1)
  if k<=9 or k>22 or e>10 or f>14:continue
  X,ca,na,ga=table(a,e);Y,cb,nb,gb=table(b,f);neg=[(f+1)*na[i]+nb[j] for i,j in it.product(range(e+1),range(f+1))];reps=[i for i in range(1,k) if i<=neg[i]]
  if len(reps)>16:continue
  print(p,k-1);print(*np.kron(np.bincount(ca),np.bincount(cb)));print(len(reps))
  for i in reps:print(*np.kron(X[i//(f+1)],Y[i%(f+1)]).ravel())
  print(p,k-1,a,b,e,f,file=__import__('sys').stderr)
