import numpy as np, sympy as sp, itertools, json, pathlib, sys
P=pathlib.Path(__file__).parent

def group(q):
 if sp.isprime(q):
  x=np.arange(q,dtype=np.int64);diff=(x[None,:]-x[:,None])%q
  square=set(int(y*y%q) for y in range(1,q));cat=np.array([0 if y==0 else 1 if y in square else 2 for y in range(q)])
  return diff,cat,(-x)%q
 if q==27:
  digits=np.array([(x%3,x//3%3,x//9) for x in range(27)],dtype=np.int64);powers=np.array([1,3,9]);diff=((digits[None,:,:]-digits[:,None,:])%3)@powers; rev=((-digits)%3)@powers
  squares=set()
  for v in digits[1:]:
   prod=np.convolve(v,v)
   for k in [4,3]:prod[k-2]+=prod[k];prod[k-3]-=prod[k]
   squares.add(int((prod[:3]%3)@powers))
  assert len(squares)==13 and 0 not in squares
  return diff,np.array([0 if y==0 else 1 if y in squares else 2 for y in range(q)]),rev
 if q in (9,25):
  prime=int(q**.5);d=next(i for i in range(2,prime) if pow(i,(prime-1)//2,prime)==prime-1);digits=np.array([(i%prime,i//prime) for i in range(q)]); powers=np.array([1,prime]); diff=((digits[None,:,:]-digits[:,None,:])%prime)@powers; rev=((-digits)%prime)@powers
  squares={int(((x*x+d*y*y)%prime)+prime*((2*x*y)%prime)) for x,y in digits[1:]};assert len(squares)==(q-1)//2
  return diff,np.array([0 if y==0 else 1 if y in squares else 2 for y in range(q)]),rev
 raise ValueError(q)

def array(A,R):
 if len(A)==2:
  a,b=A;return np.block([[a,-b[:,R]],[b[:,R],a]])
 a,b,c,d=A
 return np.block([[a,-b[:,R],-c[:,R],-d[:,R]],[b[:,R],a,-d.T[:,R],c.T[:,R]],[c[:,R],d.T[:,R],a,-b.T[:,R]],[d[:,R],-c.T[:,R],b.T[:,R],a]])

def paley(s,typ,q):
 assert sp.isprime(q)
 chi=np.array([0]+[1 if pow(i,(q-1)//2,q)==1 else -1 for i in range(1,q)],dtype=np.int8)
 Q=chi[(np.arange(q)[None,:]-np.arange(q)[:,None])%q];I=np.eye(q,dtype=np.int8)
 if typ=='I':
  assert q%4==3 and s==q+1
  H=np.ones((s,s),dtype=np.int8);H[1:,0]=-1;H[1:,1:]=Q+I
 else:
  assert q%4==1 and s==2*(q+1)
  C=np.ones((q+1,q+1),dtype=np.int8);C[0,0]=0;C[1:,1:]=Q;I=np.eye(q+1,dtype=np.int8)
  H=np.block([[C+I,C-I],[C-I,-C-I]])
 assert np.all(np.abs(H)==1);return H

