import numpy as np,json,itertools
from pathlib import Path
ROOT=Path(__file__).parent
# q = a+bi+cj+dk. Signed basis ids are 2*axis+sign.
# product table as signed one-based component index, row/column quaternion bases
M=np.array([[1,2,3,4],[2,-1,4,-3],[3,-4,-1,2],[4,3,-2,-1]])
def qmul(a,b):
 out=np.zeros(np.broadcast_shapes(a.shape,b.shape),dtype=np.int64)
 for i in range(4):
  for j in range(4):
   k=M[i,j];out[...,abs(k)-1]+=np.sign(k)*a[...,i]*b[...,j]
 return out

def words(p,e,g,masks):
 c=np.zeros(p,dtype=int);x=1
 for j in range(p-1):c[x]=1+j%e;x=x*g%p
 return 1-2*((np.array(masks,dtype=np.int64)[None,:]>>c[:,None])&1)

def ternary(p,e,g,ids):
 c=np.zeros(p,dtype=int);x=1
 for j in range(p-1):c[x]=1+j%e;x=x*g%p
 a=np.array(ids)[c];t=np.zeros((p,4),dtype=np.int64);t[np.arange(p),a//2]=1-2*(a%2);return t

def turyn59():
 # Turyn quadruple l=15, SageMath t_sequences.py, lines 268-269.
 X=[1,1,-1,1,1,1,-1,1,-1,1,1,1,-1,1,1]
 U=[1,1,1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
 Y=[1,1,1,1,-1,-1,1,-1,1,1,-1,-1,-1,-1]
 V=[1,-1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
 t=np.zeros((59,4),dtype=np.int64);t[0,0]=1;t[1:30:2,1]=X;t[2:30:2,1]=Y;t[30::2,2]=U;t[31::2,3]=V;return t

def golay17():
 a=b=np.array([1],dtype=int)
 for _ in range(3):a,b=np.r_[a,b],np.r_[a,-b]
 t=np.zeros((17,4),dtype=np.int64);t[:8,0]=a;t[8:16,1]=b;t[16,2]=1;return t

def scalar_corr(a):return np.array([np.sum(a*np.roll(a,-s,axis=0)) for s in range(len(a))])
def quat_corr(a,left):
 b=a*np.array([1,-1,-1,-1])
 if left:return np.array([qmul(a,np.roll(b,-s,axis=0)).sum(axis=0) for s in range(len(a))])
 return np.array([qmul(np.roll(b,-s,axis=0),a).sum(axis=0) for s in range(len(a))])

def make(t,w):
 # CRT enumeration gives ordinary cyclic sequence, valid for coprime lengths.
 x=np.arange(len(t)*len(w));return qmul(t[x%len(t)],w[x%len(w)])

def verify(t,w):
 assert (np.abs(t).sum(axis=1)==1).all() and (np.abs(w)==1).all()
 a=make(t,w); assert (np.abs(a)==1).all()
 c=scalar_corr(a);assert c[0]==4*len(a) and np.all(c[1:]%256==0)
 return {int(x):int(n) for x,n in zip(*np.unique(c[1:],return_counts=True))}

