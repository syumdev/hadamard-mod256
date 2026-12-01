"""Exact search of nonseparable binary sequences on F_p x F_q.
Each sequence is an arbitrary Boolean function of two ternary quadratic characters.
"""
import numpy as np
from itertools import combinations_with_replacement
from math import isqrt
from collections import Counter

def chi(p):
 assert p>=3 and all(p%i for i in range(2,isqrt(p)+1))
 c=np.full(p,2,dtype=np.int64);c[0]=0
 for i in range(1,p):c[i*i%p]=1
 return c

def transitions(c,t):
 z=np.zeros((3,3),dtype=np.int64)
 for a,b in zip(c,np.roll(c,-t)):z[a,b]+=1
 return z

def search(p,q,M):
 cp,cq=chi(p),chi(q)
 reps=lambda c:[0,int(np.where(c==1)[0][0]),int(np.where(c==2)[0][0])]
 # distinct group shift classes; use actual transition matrices, verify constancy
 P=[transitions(cp,t) for t in reps(cp)];Q=[transitions(cq,t) for t in reps(cq)]
 assert all(np.array_equal(transitions(cp,t),P[cp[t]]) for t in range(p))
 assert all(np.array_equal(transitions(cq,t),Q[cq[t]]) for t in range(q))
 Ts=np.array([np.kron(a,b) for i,a in enumerate(P) for j,b in enumerate(Q) if i or j])
 masks=range(0,512,2);V=np.array([[1-2*(mask>>i&1) for i in range(9)] for mask in masks],dtype=np.int64)
 C=np.einsum('mi,kij,mj->mk',V,Ts,V);A=C%M
 pairs={}
 for i,j in combinations_with_replacement(range(len(A)),2):pairs[tuple((A[i]+A[j])%M)]=(i,j)
 for sig,(i,j) in pairs.items():
  target=tuple(-x%M for x in sig)
  if target in pairs:
   ix=(i,j,*pairs[target]);w=[2*x for x in ix];print('SAT',p,q,M,w,'corr',C[list(ix)].sum(axis=0).tolist(),flush=True)
   # Direct check on actual group for all shifts, exact integer arithmetic
   seq=V[list(ix)][:,(cp[:,None]*3+cq[None,:])].reshape(4,p,q)
   allcorr=[]
   for a in range(p):
    for b in range(q):
     val=int((seq*np.roll(seq,(-a,-b),axis=(1,2))).sum());allcorr.append(val)
     assert (val-4*p*q*(a==b==0))%M==0
   print('all group shifts verified',Counter(allcorr),flush=True)
   return w
 print('UNSAT',p,q,M,'unique pair sums',len(pairs),flush=True)
if __name__=='__main__':
 for p,q in [(3,223),(3,419),(3,479),(5,191),(7,167),(3,491),(3,571),(3,631),(5,223)]:
  for M in (64,128):search(p,q,M)
