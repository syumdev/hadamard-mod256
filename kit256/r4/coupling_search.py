import numpy as np,itertools,sys
P=np.array([np.diag([a,b]) for a,b in itertools.product([1,-1],repeat=2)]+[np.array([[0,a],[b,0]]) for a,b in itertools.product([1,-1],repeat=2)],dtype=np.int64)
def find(p):
 c=np.full(p,2);c[0]=0;c[(np.arange(1,p)**2)%p]=1
 ts=[0,1,int(np.flatnonzero(c==2)[0])];T=np.array([np.bincount(3*c+np.roll(c,-t),minlength=9).reshape(3,3) for t in ts],dtype=np.int64)
 def corr(X,Y):return np.einsum('tij,iam,jbm->tab',T,X,Y)
 A=np.stack([np.array([np.zeros((2,2),int),U,-U.T]) for U in P]);B=np.array(list(itertools.product(P,repeat=3))); neg=np.array([0,2,1]) if p%4==3 else np.array([0,1,2]);D=A
 if p%4==1:return
 target=np.zeros((3,2,2),int);target[0]=(2*p-1)*np.eye(2,dtype=int)
 for a,AA in enumerate(A):
  for b,BB in enumerate(B):
   if np.any((corr(AA,AA)+corr(BB,BB)-target)%128):continue
   BT=BB[neg].transpose(0,2,1)
   for d,DD in enumerate(D):
    if np.any((corr(BT,BT)+corr(DD,DD)-target)%128):continue
    if np.any((-corr(AA,BT)+corr(BB,DD))%128):continue
    print('FOUND',p,a,b,d,flush=True);return AA,BB,DD
 print('none',p,flush=True)
for p in [47,59,43,11,19,23,31,67,71,79,83,103,107,127]:find(p)
