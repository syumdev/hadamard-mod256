"""Skew-core construction, finite reduction arithmetic, and exact sample checks.
The literature inputs (existence of exact H outside Table 5 up to 10000,
and skew H at every multiple of 4 below 356) are NOT independently
reconstructed here. Egan et al., arXiv:2610.27175v2, Tables 4 and 5.
NumPy is used only for concrete matrix checks; ledger arithmetic is exact.
"""
from math import isqrt
from collections import Counter

def prime(q):
 return q>=2 and all(q%d for d in range(2,isqrt(q)+1))

def paley_skew(q):
 import numpy as np
 assert q%4==3 and prime(q)
 chi=np.full(q,-1,dtype=np.int64);chi[0]=0
 for x in range(1,q):chi[x*x%q]=1
 S=np.zeros((q+1,q+1),dtype=np.int64);S[0,1:]=1;S[1:,0]=-1
 S[1:,1:]=chi[(np.arange(q)[None,:]-np.arange(q)[:,None])%q]
 assert np.array_equal(S.T,-S) and np.array_equal(S@S.T,q*np.eye(q+1,dtype=np.int64))
 return S

def core(H):
 H=H*H[:,0,None];H=H*H[0,None,:]
 return H[1:,1:]

def compose(S,matrices,M):
 import numpy as np
 b=len(matrices);q=[len(A)-1 for A in matrices];N=sum(q)
 assert S.shape==(b,b) and np.array_equal(S.T,-S)
 assert np.array_equal(S@S.T,(b-1)*np.eye(b,dtype=np.int64))
 assert all((x+1-N)%M==0 for x in q)
 C=[core(A.copy()) for A in matrices]
 for A in matrices:
  assert np.all((A@A.T-len(A)*np.eye(len(A),dtype=np.int64))%M==0)
 H=np.block([[C[i] if i==j else np.full((q[i],q[j]),S[i,j],dtype=np.int64) for j in range(b)] for i in range(b)])
 assert np.all(abs(H)==1) and H.shape==(N,N)
 return H

def threshold(M,a):
 assert M%4==0 and 0<a<M and a%4==0
 b=(a*pow(a-1,-1,M))%M;T=b*(a-1);step=T-a
 assert b%4==0 and b>=4 and step>0 and step%M==0 and step//M<=b
 return b,T

P=[599,643,719,739,751,839,859,863,907,947,971,1019,1031,1039,1051,1087,1103,1187,1223,1259,1283,1291,1319,1327,1367,1423,1427,1439,1451,1471,1487,1499,1543,1559,1567,1571,1579,1583,1619,1663,1667,1699,1747,1783,1787,1831,1847,1871,1879,1907,1979,1987,2027,2039,2063,2083,2087,2099,2203,2207,2251,2287,2339,2347,2371,2383,2399,2423,2459]
UNKNOWN={4*x for x in P}|{4*k*x for k,ps in [(3,[223,419,479,491,571,631,643]),(5,[191,223,359,419,443,463]),(7,[167,283,347]),(9,[191]),(11,[179]),(13,[167,179])] for x in ps}|{8*x for x in [599,719,739,839,1031,1087]}
assert len(UNKNOWN)==95

def character_witness(N,M):
 q=N//4
 if not prime(q) or q%4!=3:return None
 for a in range(5):
  for b in range(5-a):
   C=(4-a)*q-a-4*b
   if C%M==0:return a,b,C
 return None

def ledger(M):
 base=set(); print('MODULUS',M)
 for a in range(4,M,8):
  b,T=threshold(M,a);B=list(range(a,T,M));base.update(B)
  print('a,b,T,base count:',a,b,T,len(B))
 candidates=sorted(base&UNKNOWN)
 covered={N:character_witness(N,M) for N in candidates if character_witness(N,M) is not None}
 remaining=sorted(set(candidates)-set(covered))
 print('base count',len(base),'maximum base order',max(base))
 print('not listed as exact in survey:',candidates)
 print('covered by prime character construction:',covered)
 print('remaining',remaining,len(remaining))
 return remaining

def sample_checks():
 import numpy as np
 for M,a,b in [(64,44,4),(128,4,44),(128,44,4)]:
  if not prime(a+M-1):continue
  S=paley_skew(b-1);A=np.eye(a,dtype=np.int64)+paley_skew(a-1);B=np.eye(a+M,dtype=np.int64)+paley_skew(a+M-1)
  for j in (0,1,min(2,b)):
   H=compose(S,[B]*j+[A]*(b-j),M);N=len(H);E=H@H.T-N*np.eye(N,dtype=np.int64)
   assert np.all(E%M==0)
   print('sample verified',M,a,b,j,N,'offdiag defects',sorted(set(E.ravel())))
if __name__=='__main__':
 assert ledger(64)==[2676,2876]
 assert len(ledger(128))==30
 sample_checks()
