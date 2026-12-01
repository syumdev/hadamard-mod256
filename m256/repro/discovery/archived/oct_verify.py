import numpy as np,json,pathlib,itertools,sys
from verify import group,paley,seed_corner
P=pathlib.Path(__file__).parent
# Cayley-Dickson multiplication: (a,b)(c,d)=(ac-conj(d)b, da+b conj(c)).
def mul(x,y):
 if len(x)==1:return x*y
 h=len(x)//2;a,b=x[:h],x[h:];c,d=y[:h],y[h:]
 def conj(v):return v*np.array([1]+[-1]*(len(v)-1),dtype=np.int64)
 return np.r_[mul(a,c)-mul(conj(d),b),mul(d,a)+mul(b,conj(c))]
def coeff(t):
 I=np.eye(t,dtype=np.int64);E=np.array([np.column_stack([mul(I[i],I[j]) for j in range(t)]) for i in range(t)])
 assert np.all(np.sum(abs(E),axis=0)==1)
 for i in range(t):
  for j in range(t):assert np.array_equal(E[i]@E[j].T+E[j]@E[i].T,2*I if i==j else np.zeros_like(I))
 A=E.sum(0);assert np.all(abs(A)==1) and np.array_equal(A@A.T,t*I)
 return E,A.astype(np.int8)

def validate(r,build=True):
 N,s,t,p,a,b=[r[k] for k in ('N','s','t','p','a','b')];assert N==s+t*(p-1) and (N-s)%256==0 and (p-1)%128==0
 da,ca,ra=group(a);db,cb,rb=group(b);cat=(3*ca[:,None]+cb).ravel();W=np.array([1-2*((m>>cat)&1) for m in r['masks']],dtype=np.int64).reshape(t,a,b);assert np.all(W.sum(axis=(1,2))%256==r['row_sums'])
 rev=(ra[:,None]*b+rb[None,:]).ravel();assert np.array_equal(W.reshape(t,p),W.reshape(t,p)[:,rev]);assert sum((x-1)//128 for x in r['row_sums'])%2==0
 corr=np.array([np.sum(W*W[:,da[i,:,None],db[j,None,:]]) for i in range(a) for j in range(b)],dtype=np.int64);assert corr[0]==t*p and np.all((corr[1:]-(t-s))%256==0)
 E,A=coeff(t);H=paley(s,*r['seed']);H=seed_corner(H,A);assert np.array_equal(H[:t,:t],A)
 r['correlation_histogram']={int(x):int(y) for x,y in zip(*np.unique(corr[1:],return_counts=True))};print('PASS PATCH AND CORNER',r,flush=True)
 if not build:return
 idx=(da[:,None,:,None]*b+db[None,:,None,:]).reshape(p,p);K=sum(np.kron(e.astype(np.int8),w[idx].astype(np.int8)) for e,w in zip(E,W.reshape(t,p)));assert np.all(abs(K)==1)
 X=np.block([[K,np.repeat(H[:t,t:],p,axis=0)],[np.repeat(H[t:,:t],p,axis=1),H[t:,t:]]]);assert X.shape==(N,N) and np.all(abs(X)==1)
 for name,M in [('rows',X),('columns',X.T)]:np.packbits(M<0,axis=1,bitorder='little').tofile(P/f'{N}.{name}.packed')
if __name__=='__main__':
 verified={}
 for n,r in json.load(open(P/'oct_candidates.json')).items():
  try:validate(r);verified[n]=r
  except AssertionError as e:print('FAILED',n,str(e),flush=True)
 json.dump(verified,open(P/'oct_verified.json','w'),indent=2)
