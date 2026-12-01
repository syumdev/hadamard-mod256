"""Exact cyclotomic signature search, mod256, independent of existing solutions."""
from pathlib import Path
import numpy as np, sympy as sp
from cyclotomic_mod128 import primitive
from universal_mod64_audit import gs
ROOT=Path(__file__).resolve().parent

def search(p,d,M=256):
 g=primitive(p);cat=np.zeros(p,dtype=np.int64);x=1
 for i in range(p-1):cat[x]=1+i%d;x=x*g%p
 T=[];seen=set()
 for c in range(1,d+1):
  t=int(np.flatnonzero(cat==c)[0]);A=np.bincount(cat*(d+1)+np.roll(cat,t),minlength=(d+1)**2).reshape(d+1,d+1);A=A+A.T
  if A.tobytes() not in seen:seen.add(A.tobytes());T.append(A)
 # Fix the sign at zero; each row autocorrelation unchanged by overall sign.
 masks=np.arange(1<<d,dtype=np.int64)*2
 V=1-2*((masks[:,None]>>np.arange(d+1))&1)
 C=np.einsum('mi,kij,mj->mk',V,np.array(T),V,optimize=True)//2
 assert np.all((C-p)%4==0)
 A,ind=np.unique(((C-p)//4)% (M//4),axis=0,return_index=True)
 target=(-p)%(M//4);m=len(A);n=A.shape[1];print('search',p,d,'signatures',m,'classes',n,flush=True)
 if m>6500:return None
 # pair enumeration exact: each normalized coordinate fits in 6 bits; pad to avoid carries.
 if n<=9:
  lanes=(np.uint64(1)<<np.arange(0,7*n,7,dtype=np.uint64));mask=np.uint64(M//4-1)*lanes.sum();enc=(A.astype(np.uint64)*lanes).sum(axis=1)
  i,j=np.triu_indices(m);keys=(enc[i]+enc[j])&mask;sort=np.argsort(keys);keys=keys[sort];i=i[sort];j=j[sort]
  wanted=((np.uint64(M//4+target)*lanes.sum())-keys)&mask
  loc=np.searchsorted(keys,wanted);ok=(loc<len(keys))&(keys[np.minimum(loc,len(keys)-1)]==wanted)
  if np.any(ok):
   a=int(np.flatnonzero(ok)[0]);b=int(loc[a]);idx=[i[a],j[a],i[b],j[b]]
  else:return None
 else:
  pairs={}
  for i in range(m):
   rows=((A[i]+A[i:])%(M//4)).astype(np.uint8)
   for j,r in enumerate(rows,i):pairs[r.tobytes()]=(i,j)
  for k,(i,j) in pairs.items():
   want=((target-np.frombuffer(k,dtype=np.uint8).astype(int))%(M//4)).astype(np.uint8).tobytes()
   if want in pairs:idx=[i,j,*pairs[want]];break
  else:return None
 W=V[ind[idx]][:,cat];C=[int(np.sum(W*np.roll(W,t,axis=1))) for t in range(p)]
 assert C[0]==4*p and all(x%M==0 for x in C[1:])
 print('SAT',4*p,'d',d,'masks',masks[ind[idx]].tolist(),'correlations',sorted(set(C)),flush=True)
 np.save(ROOT/f'mod256_words_{4*p}.npy',W);return W

if __name__=='__main__':
 import sys
 for N in map(int,sys.argv[1:]):
  p=N//4
  if not sp.isprime(p):continue
  for d in sp.divisors(p-1):
   if d>12:break
   W=search(p,d)
   if W is not None:break
