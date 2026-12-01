"""Explicit order-2876 modulo-64 construction from weighted GS and rank-one-per-row core coupling.
Run with Python 3 and numpy; no database or external matrix input.
"""
import numpy as np
from math import isqrt
from collections import Counter

WORDS=np.array([[11,-1,-1,1,-1,1,1,1,1,1,1],
 [11,-1,-1,-1,1,-1,-1,-1,-1,1,1],
 [1,-1,-1,-1,-1,1,-1,-1,1,1,-1],
 [1,-1,1,1,-1,-1,1,1,-1,1,-1]],dtype=np.int64)
A2=np.array([[1,1],[1,-1]],dtype=np.int64)

def aux():
 n=11; I=np.eye(44,dtype=np.int64)
 corr=[int(np.sum(WORDS*np.roll(WORDS,t,axis=1))) for t in range(n)]
 assert corr==[284]+[0]*10
 A,B,C,D=[np.array([np.roll(a,i) for i in range(n)]) for a in WORDS]
 R=np.eye(n,dtype=np.int64)[(-np.arange(n))%n]
 W=np.block([[A,-B@R,-C@R,-D@R],[B@R,A,-D.T@R,C.T@R],[C@R,D.T@R,A,-B.T@R],[D@R,-C.T@R,B.T@R,A]])
 assert np.array_equal(W@W.T,284*I)
 order=[x for k in (0,2) for i in range(n) for x in (k*n+i,(k+1)*n+(-i)%n)]
 W=W[np.ix_(order,order)]
 G=np.array([[1,-1],[1,1]],dtype=np.int64)
 for i in range(22):assert np.array_equal(W[2*i:2*i+2,2*i:2*i+2],11*G)
 T=W@np.kron(np.eye(22,dtype=np.int64),G.T)//2
 assert np.array_equal(T@T.T,142*I)
 P=T-11*I
 blocks=P.reshape(22,2,22,2).transpose(0,2,1,3)
 rank1=0
 for i in range(22):
  for j in range(22):
   B=blocks[i,j]
   if i==j:assert np.all(B==0)
   else:
    assert np.all(abs(B).sum(axis=1)==1)
    rank1+=int(np.linalg.det(B)==0)
 assert np.array_equal(P@P.T+11*(P+P.T),21*I)
 print('weighted GS correlations:',corr)
 print('auxiliary T Gram: 142 I; rank-one offdiagonal blocks:',rank1,'of',22*21)
 return P

def paley2(q):
 assert q%4==1 and all(q%d for d in range(2,isqrt(q)+1))
 chi=np.full(q,-1,dtype=np.int64);chi[0]=0
 for x in range(1,q):chi[x*x%q]=1
 C=np.ones((q+1,q+1),dtype=np.int64);C[0,0]=0
 C[1:,1:]=chi[(np.arange(q)[None,:]-np.arange(q)[:,None])%q]
 I=np.eye(q+1,dtype=np.int64)
 assert np.array_equal(C.T,C) and np.array_equal(C@C.T,q*I)
 H=np.block([[C+I,C-I],[C-I,-C-I]])
 assert np.array_equal(H@H.T,len(H)*np.eye(len(H),dtype=np.int64))
 return H

def split(H):
 H=H*H[:,0,None]; H=H*H[0,None,:]
 j=np.flatnonzero(H[1]==-1)[0];H[:,[1,j]]=H[:,[j,1]]
 assert np.array_equal(H[:2,:2],A2)
 E=H[2:,:2]@A2//2;F=A2@H[:2,2:]//2;D=H[2:,2:]
 assert np.all(abs(E).sum(axis=1)==1) and np.all(abs(F).sum(axis=0)==1)
 return E,F,D

def build():
 P=aux();C=[split(paley2(61))]*21+[split(paley2(157))]
 q=[len(e) for e,_,_ in C];N=sum(q);assert N==2876
 blocks=P.reshape(22,2,22,2).transpose(0,2,1,3)
 W=np.diag(np.repeat(q,2));R=P@W@P.T-2*(P+P.T)
 assert np.all((R-2*np.eye(44,dtype=np.int64))%64==0)
 H=np.block([[C[i][2] if i==j else C[i][0]@blocks[i,j]@A2@C[j][1] for j in range(22)] for i in range(22)])
 assert H.shape==(N,N) and np.all(abs(H)==1)
 return H

def verify(H):
 # Exact independent all-pairs Hamming-distance calculation, no modular shortcut.
 N=len(H); words=[int.from_bytes(row.tobytes(),'little') for row in np.packbits(H<0,axis=1)]
 count=Counter()
 for i,x in enumerate(words):
  for y in words[:i]:count[N-2*(x^y).bit_count()]+=1
 assert sum(count.values())==N*(N-1)//2
 assert all(v%64==0 for v in count)
 print('order:',N,'row pairs:',sum(count.values()))
 print('inner product counts:',dict(sorted(count.items())))
 print('mod 64:',True,'mod 128:',all(v%128==0 for v in count))
 return count

if __name__=='__main__':
 H=build();verify(H);np.savez_compressed('/mnt/data/mod64_2876_matrix.npz',H=H.astype(np.int8))
