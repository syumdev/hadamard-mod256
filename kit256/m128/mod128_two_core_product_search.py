"""Two-core border: exact product-orbit character searches on composite lengths."""
import numpy as np,itertools,json
from math import prod
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parent
M=128

def cyclic_partition(p,e,d):
 q=p**e;g=int(sp.primitive_root(q));cat=np.zeros(q,dtype=np.int64);offset=1
 for j in range(e):
  r=p**(e-j);o=int(sp.totient(r));k=int(np.gcd(d,o));x=1
  for i in range(o):cat[p**j*x]=offset+i%k;x=x*g%r
  offset+=k
 return cat

def scheme(c):
 q=len(c);d=int(c.max())+1;Ts=[];seen=set()
 for i in range(d):
  t=int(np.flatnonzero(c==i)[0]);A=np.bincount(c*d+np.roll(c,t),minlength=d*d).reshape(d,d)
  Ts.append(A)
 return Ts

def search(v,cs,description):
 Ts=[scheme(c) for c in cs];T=[];seen=set();W=None
 for j,parts in enumerate(itertools.product(*Ts)):
  A=np.ones((1,1),dtype=np.int64)
  for P in parts:A=np.kron(A,P)
  if j==0:W=A.diagonal();continue
  A=A+A.T;k=A.tobytes()
  if k not in seen:seen.add(k);T.append(A)
 d=len(W)-1; pools=[{},{}]; survivors=[0,0]
 for lo in range(0,1<<d,16384):
  mask=np.arange(lo,min(lo+16384,1<<d),dtype=np.int64)*2
  V=1-2*((mask[:,None]>>np.arange(d+1))&1);r=V@W
  keep=np.isin(r%128,[1,127,65,63,69,59,5,123]);V=V[keep];r=r[keep];mask=mask[keep]
  if not len(V):continue
  C=np.stack([np.sum((V@A)*V,axis=1)//2%M for A in T],axis=1)
  for m,rr,c in zip(mask,r,C):
   for sign in [1,-1]:
    R=int(sign*rr%128)
    if R in [1,65]:pools[0][(R,c.astype(np.uint8).tobytes())]=(int(m),sign);survivors[0]+=1
    if R in [69,5]:pools[1][(R,c.astype(np.uint8).tobytes())]=(int(m),sign);survivors[1]+=1
 for (r,c),(m,s) in pools[0].items():
  key=((70-r)%128,((10-np.frombuffer(c,dtype=np.uint8).astype(int))%128).astype(np.uint8).tobytes())
  if key not in pools[1]:continue
  n,t=pools[1][key];cat=np.zeros(v,dtype=np.int64);x=np.arange(v)
  for C in cs:cat=cat*(int(C.max())+1)+C[x%len(C)]
  A=s*(1-2*((m>>cat)&1));B=t*(1-2*((n>>cat)&1))
  assert (A.sum()+B.sum()+58)%128==0 and (A.sum()-B.sum()-60)%128==0
  corr=np.array([A@np.roll(A,j)+B@np.roll(B,j) for j in range(v)]);assert all((corr[1:]-10)%128==0)
  print('SAT',v,description,m,s,n,t,'sums',A.sum(),B.sum(),'corr',np.unique(corr,return_counts=True),flush=True)
  np.save(ROOT/'mod128_two_core_border_words.npy',np.array([A,B]));return True
 print('UNSAT',v,description,'categories',d+1,'constraints',len(T),'survivors',survivors,flush=True);return False

if __name__=='__main__':
 for v in range(35,1404,64):
  fac=list(sp.factorint(v).items())
  if len(fac)<2:continue
  options=[]
  for p,e in fac:
   O=[];seen=set()
   for d in sp.divisors(int(sp.totient(p**e))):
    c=cyclic_partition(p,e,d);k=c.tobytes()
    if k not in seen and c.max()<20:O.append((int(d),c));seen.add(k)
   options.append(O)
  for parts in itertools.product(*options):
   cs=[c for _,c in parts];desc=[(p,e,d) for (p,e),(d,_) in zip(fac,parts)]
   if prod(int(c.max())+1 for c in cs)>20:continue
   if search(v,cs,desc):quit()
