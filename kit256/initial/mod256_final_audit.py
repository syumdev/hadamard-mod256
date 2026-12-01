"""Replay improved odd-length ledgers and all explicit mod256 autocorrelation witnesses."""
import json
from pathlib import Path
from collections import Counter
import numpy as np
from mod256_reduction import ledger,exact_by_standard,pair_coupling
from mod256_witnesses import words
from skew_core_reduction import UNKNOWN,character_witness
from universal_mod64_audit import cats
ROOT=Path(__file__).resolve().parent

def exact_corr(V,M):
 L=V.shape[1];assert V.shape==(4,L) and np.all(abs(V)==1)
 W=[int.from_bytes(np.packbits(v<0,bitorder='little').tobytes(),'little') for v in V];mask=(1<<L)-1
 C=[4*L-2*sum((w^(((w<<t)&mask)|(w>>(L-t)))).bit_count() for w in W) for t in range(1,L)]
 assert all(c%M==0 for c in C)
 return sorted(set(C))

def quad_from_pair(A,B):
 A=np.array(A,dtype=np.int64);B=np.array(B,dtype=np.int64);m=len(A);assert len(B)==m
 F=np.zeros((4,2*m+1),dtype=np.int64);F[0,:m]=A;F[1,m:2*m]=B;F[2,-1]=1
 H4=np.array([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]],dtype=np.int64)
 return H4@F

def family(M,r,n):
 assert M>=64 and M&(M-1)==0 and n>=0
 if r==1:
  a=b=np.ones(n,dtype=np.int64);steps=M.bit_length()-4
 else:
  assert r==5
  a=np.r_[np.tile([1,1,1,1],n),[1,-1],np.tile([1,-1,-1,1],n)]
  b=np.r_[np.tile([1,1,-1,-1],n),[1,1],np.tile([1,-1,1,-1],n)]
  steps=M.bit_length()-7
 for _ in range(steps):a,b=np.r_[a,b],np.r_[a,-b]
 V=quad_from_pair(a,b)
 assert V.shape==(4, (M//4)*n+1 if r==1 else (M//4)*n+1+M//16)
 return V

if __name__=='__main__':
 for b in (34,78):assert pair_coupling(b) is not None;print('new exact skew monomial coupling',b,'verified')
 for M in (128,256):
  for r in (1,5):
   for n in range(13):exact_corr(family(M,r,n),M)
  B,_=ledger(M);original=len(B);B={n for n in B if n%M not in {4,4+M//4}}
  assert len(B)==(197 if M==128 else 976)
  print('M',M,'core ledger',original,'after direct pair families',len(B))
  if M==128:
   assert B&UNKNOWN=={2396,2876,3004};print('remaining 2876 subject to catalog + prior witnesses');continue
  U={n for n in B if (n<=10000 and n in UNKNOWN) or (n>10000 and not exact_by_standard(n))}
  P={n:character_witness(n,256) for n in U if character_witness(n,256)}
  X={int(n):v for n,v in json.loads((ROOT/'mod256_extended_products.json').read_text()).items()}
  for n,(a,b,c) in sorted(P.items()):
   p=n//4;cat=cats(p);L=np.where(cat==2,-1,1);K=np.ones(p,dtype=np.int64);K[0]=-1
   V=np.array([L]*a+[K]*b+[np.ones(p,dtype=np.int64)]*(4-a-b))
   print('prime witness',n,exact_corr(V,256))
  for n,(p,q,ms) in sorted(X.items()):
   x=np.arange(p*q);cat=3*cats(p)[x%p]+cats(q)[x%q];V=1-2*((np.array(ms,dtype=np.int64)[:,None]>>cat)&1)
   print('product witness',n,exact_corr(V,256))
  W=set(P)|set(X);remaining=U-W
  assert len(W)==24 and len(U)==150 and len(U&W)==23 and len(remaining)==127
  print('Catalog or standard constructions',len(B)-len(U),'new covered base cases',len(U&W),'remaining',len(remaining),'below10000',sum(n<=10000 for n in remaining),'above10000',sum(n>10000 for n in remaining))
  print('remaining orders',sorted(remaining))
  (ROOT/'mod256_remaining_orders.json').write_text(json.dumps(sorted(remaining),indent=2))
