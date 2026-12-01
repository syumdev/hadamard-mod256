import numpy as np, sympy as sp, sys, math
from sympy.ntheory.modular import crt

def partitions(m,K):
 fac=sp.factorint(m)
 if len(fac)!=2:return
 p,q=fac;P=p**fac[p];Q=q**fac[q];g=sp.primitive_root(P);h=sp.primitive_root(Q)
 if g is None or h is None:return
 u=int(sp.totient(P));v=int(sp.totient(Q))
 for d in sp.divisors(math.gcd(u,v)):
  if d==1 or d+3>K:continue
  for t in range(1,d):
   if math.gcd(t,d)!=1:continue
   a=int(crt([P,Q],[g,pow(int(h),-t,Q)])[0]);b=int(crt([P,Q],[1,pow(int(h),d,Q)])[0]);c=np.full(m,-1,dtype=np.int64);i=0
   for z in range(m):
    if c[z]>=0:continue
    c[z]=i;stack=[z]
    while stack:
     w=stack.pop()
     for v0 in (w*a%m,w*b%m):
      if c[v0]<0:c[v0]=i;stack.append(v0)
    i+=1
   if i<=K:yield c,f'coupled:{a}:{b}'

def write(m,c,desc):
 k=int(c.max())+1;counts=np.bincount(c,minlength=k);reps=[int(np.flatnonzero(c==i)[0]) for i in range(1,k)];tabs=[np.bincount(k*c+np.roll(c,-t),minlength=k*k) for t in reps];print(m,k,desc,*counts,*[int(x) for a in tabs for x in a])
if __name__=='__main__':
 N=int(sys.argv[1]);K=int(sys.argv[2]);start=int(sys.argv[3]) if len(sys.argv)>3 else 2
 for m in range(start,N+1):
  for c,d in partitions(m,K):write(m,c,d)
