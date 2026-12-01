import numpy as np,sympy as sp,itertools as it,sys
exec(open('search_refined.py').read().split('for p in range(129')[0])
for p in (1659,2035):
 fac=sp.factorint(p);a,b,c=sorted(fac)
 for e,f,h in it.product(sp.divisors(a-1),sp.divisors(b-1),sp.divisors(c-1)):
  k=(e+1)*(f+1)*(h+1)
  if k<10 or k>22:continue
  X,ca,na,ga=table(a,e);Y,cb,nb,gb=table(b,f);Z,cc,nc,gc=table(c,h)
  inds=list(it.product(range(e+1),range(f+1),range(h+1)));reps=[(i,j,l) for i,j,l in inds[1:] if (i,j,l)<=(na[i],nb[j],nc[l])]
  if len(reps)>16:continue
  print(p,k-1);print(*np.kron(np.kron(np.bincount(ca),np.bincount(cb)),np.bincount(cc)));print(len(reps))
  for i,j,l in reps:print(*np.kron(np.kron(X[i],Y[j]),Z[l]).ravel())
  print(p,k-1,a,b,c,e,f,h,file=sys.stderr)
