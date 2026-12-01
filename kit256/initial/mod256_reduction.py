"""Exact finite reduction arithmetic using one- and two-row skew couplings.
Catalog inputs: Egan et al. arXiv:2610.27175v2 Tables 3-5. Not formalized.
All two-row coupling certificates are constructed and checked here.
"""
from pathlib import Path
import numpy as np,sympy as sp,itertools
from skew_core_reduction import UNKNOWN,threshold
from mod128_weighted_core import auxiliary
ROOT=Path(__file__).resolve().parent
WORD_LENGTHS={9,11,15,17,19,23,27,39}

def pp(q):return q>1 and len(sp.factorint(q))==1

def symconference(q):
 assert q%4==1 and pp(q)
 p,e=next(iter(sp.factorint(q).items()));p=int(p);e=int(e)
 if e==1:
  chi=np.full(q,-1,dtype=np.int64);chi[0]=0
  for x in range(1,q):chi[x*x%q]=1
  C=chi[(np.arange(q)[None,:]-np.arange(q)[:,None])%q]
 else:
  x=sp.Symbol('x');poly=None
  for coeff in itertools.product(range(p),repeat=e):
   if coeff[0] and sp.Poly(x**e+sum(c*x**i for i,c in enumerate(coeff)),x,modulus=p).is_irreducible:
    poly=list(coeff);break
  assert poly is not None
  digits=[[a//p**i%p for i in range(e)] for a in range(q)]
  enc=lambda v:sum(c*p**i for i,c in enumerate(v))
  def mul(a,b):
   z=[0]*(2*e-1)
   for i,x in enumerate(digits[a]):
    for j,y in enumerate(digits[b]):z[i+j]=(z[i+j]+x*y)%p
   for k in range(2*e-2,e-1,-1):
    for j,c in enumerate(poly):z[k-e+j]=(z[k-e+j]-z[k]*c)%p
   return enc(z[:e])
  chi=np.full(q,-1,dtype=np.int64);chi[0]=0
  for a in range(1,q):chi[mul(a,a)]=1
  C=np.array([[chi[enc([(y-x)%p for x,y in zip(a,b)])] for b in digits] for a in digits],dtype=np.int64)
 S=np.ones((q+1,q+1),dtype=np.int64);S[0,0]=0;S[1:,1:]=C
 assert np.array_equal(S,S.T) and np.array_equal(S@S.T,q*np.eye(q+1,dtype=np.int64))
 return S

def pair_coupling(b):
 if b//2 in WORD_LENGTHS: P=auxiliary(b,1)
 elif b==2:P=np.kron(np.array([[0,1],[1,0]]),np.array([[0,1],[-1,0]]))
 elif pp(b-1):P=np.kron(symconference(b-1),np.array([[0,1],[-1,0]]))
 else:return None
 assert P.shape==(2*b,2*b) and np.array_equal(P.T,-P) and np.array_equal(P@P.T,(b-1)*np.eye(2*b,dtype=np.int64))
 for i in range(b):
  for j in range(b):
   B=P[2*i:2*i+2,2*j:2*j+2];assert np.all(abs(B).sum(axis=1)==(i!=j)) and np.all(abs(B).sum(axis=0)==(i!=j))
 return P

def ledger(M):
 base=set();rows=[]
 for a in range(4,M,8):
  b1,t1=threshold(M,a);b2=(a//2*pow(a//2-1,-1,M//2))%(M//2);t2=b2*(a-2)
  if a<t2<t1 and pair_coupling(b2) is not None:b,T,d=b2,t2,2
  else:b,T,d=b1,t1,1
  assert (T-a)%M==0 and 0<(T-a)//M<=b and T==b*(a-d)
  rows.append((a,b,d,T,(T-a)//M));base.update(range(a,T,M))
 return base,rows

def exact_by_standard(N):
 # Conservative existence check, not a direct matrix generation. Table 3 T and WT data.
 if (N%4)==0 and pp(N-1) and (N-1)%4==3:return 'Paley I'
 if N%4==0 and pp(N//2-1) and (N//2-1)%4==1:return 'Paley II'
 L=N//4
 T={i for i in range(1,101) if i!=97}|{97,103,109,151,163,181,197}
 WT=set(range(1,70,2))|{73,79,91,93,95,97,103,109,111,127,133,181}
 # Williamson-type matrices at w=(q+1)/2 for q=1 mod4 prime powers.
 def wt(w):return w in WT or (w>1 and (2*w-1)%4==1 and pp(2*w-1))
 for t in sp.divisors(L):
  w=L//t
  if t in T and wt(w):return 'Cooper-Wallis'
  if t>1 and t in T and pp(4*w-1) and (4*w-1)%8==3:return 'Paley-Miyamoto blocks'
 return None

if __name__=='__main__':
 for M in (128,256):
  B,rows=ledger(M); print('M',M,'a,b,d,T,base_count'); print(*rows,sep='\n')
  hi={N for N in B if N>10000};lo=B-hi
  covered={N:exact_by_standard(N) for N in hi if exact_by_standard(N)}
  print('total',len(B),'max',max(B),'<=10000',len(lo),'catalog exceptions',sorted(lo&UNKNOWN),'above 10000',len(hi),'standard-covered above 10000',len(covered),'not covered above10000',len(hi-covered.keys()))
  if M==128:assert len(B)==201 and B&UNKNOWN=={2396,2876,3004}
  if M==256:
   assert len(B)==1003
   witness={2396,4676,7924,9716};assert witness<=B&UNKNOWN
   print('unresolved below10000',sorted((lo&UNKNOWN)-witness),'unresolved above10000',sorted(hi-covered.keys()))
