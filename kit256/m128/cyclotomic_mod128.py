import numpy as np
from math import isqrt
from universal_mod64_audit import gs
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def primitive(p):
 n=p-1;f=[];x=n
 for k in range(2,isqrt(n)+1):
  if x%k==0:
   f.append(k)
   while x%k==0:x//=k
 if x>1:f.append(x)
 return next(g for g in range(2,p) if all(pow(g,n//k,p)!=1 for k in f))

def search(p,d,M=128):
 assert (p-1)%d==0
 g=primitive(p);cat=np.zeros(p,dtype=np.int64);x=1
 for i in range(p-1):cat[x]=1+i%d;x=x*g%p
 T=[];seen=set()
 for c in range(1,d+1):
  t=int(np.where(cat==c)[0][0]);A=np.bincount(cat*(d+1)+np.roll(cat,t),minlength=(d+1)**2).reshape(d+1,d+1);A=A+A.T
  if A.tobytes() not in seen:seen.add(A.tobytes());T.append(A)
 V=1-2*((np.arange(1<<d,dtype=np.int64)[:,None]>>np.arange(d+1))&1);V[:,d]=1
 C=np.einsum('mi,kij,mj->mk',V,np.array(T),V)//2
 C=(C%M)//1
 # vector packed base 128; if <=9 signatures fit 63 bits; coefficients are fixed mod4 so use /4 after subtracting p
 A=((C-p)%M)//4;sh=np.arange(len(T),dtype=np.int64)*5
 assert len(T)<=12
 def enc(x):return np.sum((x%32)<<sh,axis=-1)
 z=enc(A[:,None,:]+A[None,:,:]).ravel();o=np.argsort(z);z=z[o]
 target=(-p)%32
 for i,s in enumerate(A):
  q=enc(target-s-A);ix=np.searchsorted(z,q);ok=(ix<len(z))&(z[np.minimum(ix,len(z)-1)]==q)
  if np.any(ok):
   j=int(np.flatnonzero(ok)[0]);k,l=divmod(int(o[ix[j]]),len(V));W=V[[i,j,k,l]][:,cat]
   corr=[int(np.sum(W*np.roll(W,t,axis=1))) for t in range(p)]
   assert all(x%M==0 for x in corr[1:]);print('SAT',p,d,[i,j,k,l],set(corr),flush=True)
   np.save(ROOT/f'cyclo{p}.npy',W);return W
 print('UNSAT',p,d,'shift classes',len(T),'functions',len(V),flush=True)

if __name__=='__main__':
 for d in [2,3,5,6,10]:
  W=search(751,d)
  if W is not None:break
