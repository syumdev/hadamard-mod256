"""Explicit modular 128 constructions; all input matrices generated directly."""
import numpy as np
from pathlib import Path
from functools import lru_cache
from mod64_2876_own_certificate import A2, split, paley2, WORDS
from skew_core_reduction import paley_skew,prime
from universal_mod64_audit import gs
ROOT=Path(__file__).resolve().parent
TARGETS=[2876,3004,3436,3452,3788,4076,4156,4204,4348,4412,4460,5692,5708,5756,5884,5948,5996,6236,6268,6476,6876,6988,7132,7148,7388]
def basewords(n):
 if n==11:
  V=WORDS.copy();V[:2,0]=1
 else: V=np.loadtxt(ROOT/f'weight_inv_{n}.txt',dtype=np.int64)
 assert V.shape==(4,n) and np.all(abs(V)==1) and np.all(V[:,0]==1)
 assert all(np.sum(V*np.roll(V,t,axis=1))==0 for t in range(1,n))
 assert all(V[0,t]+V[0,-t]+V[1,t]+V[1,-t]==0 for t in range(1,n))
 return V
@lru_cache(None)
def auxiliary(b,w):
 n=b//2;V=basewords(n);V[:2,0]=w
 assert all(np.sum(V*np.roll(V,t,axis=1))==0 for t in range(1,n))
 W=gs(V);I=np.eye(2*b,dtype=np.int64)
 assert np.array_equal(W@W.T,(2*w*w+4*n-2)*I)
 order=[x for k in (0,2) for i in range(n) for x in (k*n+i,(k+1)*n+(-i)%n)]
 W=W[np.ix_(order,order)];G=np.array([[1,-1],[1,1]],dtype=np.int64)
 Z=W@np.kron(np.eye(b,dtype=np.int64),G.T)
 assert np.all(Z%2==0)
 P=Z//2-w*I
 assert np.array_equal(P@P.T+w*(P+P.T),(b-1)*I)
 blocks=P.reshape(b,2,b,2).transpose(0,2,1,3)
 for i in range(b):
  for j in range(b):
   B=blocks[i,j]
   if i==j:assert np.all(B==0)
   else:assert np.all(abs(B).sum(axis=0)==1) and np.all(abs(B).sum(axis=1)==1)
 return P
@lru_cache(None)
def exact(n):
 if prime(n-1) and (n-1)%4==3: H=np.eye(n,dtype=np.int64)+paley_skew(n-1)
 elif prime(n//2-1) and (n//2-1)%4==1:H=paley2(n//2-1)
 elif n%4==0 and n//4 in [11,15,19,23,27]:H=gs(basewords(n//4))
 else:raise ValueError(n)
 assert H.shape==(n,n) and np.all(abs(H)==1) and np.array_equal(H@H.T,n*np.eye(n,dtype=np.int64))
 return H
def sizes(N,b,a):
 k=(N-b*(a-2))//128
 if k<0:raise ValueError('below threshold')
 choices=[]
 for j in range(min(k,4)+1):
  try:exact(a+128*j);choices.append(j)
  except ValueError:pass
 assert 0 in choices
 dp={0:[]}
 for _ in range(b):
  dp={x+j:lst+[j] for x,lst in dp.items() for j in reversed(choices) if x+j<=k}
 assert k in dp,(N,k,choices)
 return [a+128*j for j in dp[k]]
def build(N):
 a=N%128;b=(a//2*pow(a//2-1,-1,64))%64;w=(-pow(a//2-1,-1,64))%64;w=min(w,w-64,key=abs)
 import json
 recipe=json.loads((ROOT/"mod128_core_recipes.json").read_text())[str(N)]
 ns=[int(x) for x,k in recipe.items() for _ in range(k)];q=[x-2 for x in ns];assert sum(q)==N and all((x-N)%128==0 for x in ns)
 P=auxiliary(b,w);blocks=P.reshape(b,2,b,2).transpose(0,2,1,3)
 R=P@np.diag(np.repeat(q,2))@P.T-2*(P+P.T)
 assert np.all((R-2*np.eye(2*b,dtype=np.int64))%128==0)
 C=[split(exact(x).copy()) for x in ns]
 H=np.block([[C[i][2].astype(np.int8) if i==j else (C[i][0]@blocks[i,j]@A2@C[j][1]).astype(np.int8) for j in range(b)] for i in range(b)])
 assert H.shape==(N,N) and np.all(abs(H)==1)
 from collections import Counter
 print('N',N,'b',b,'w',w,'cores',dict(Counter(ns)),flush=True)
 return H
if __name__=='__main__':
 import sys,subprocess
 for N in map(int,sys.argv[1:] or TARGETS[2:]):
  H=build(N);path=ROOT/'temp_mod128_packed.bin';np.packbits(H<0,axis=1).tofile(path)
  subprocess.run([str(ROOT/'verify_packed'),str(N),str(path),'128'],check=True);path.unlink()
