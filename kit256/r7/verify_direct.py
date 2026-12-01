import numpy as np, sympy as sp, json, pathlib
from verify import array
P=pathlib.Path(__file__).parent
records=[dict(N=3820,a=5,b=191,e=4,f=2,masks=[398,4726,5864,602]),dict(N=10444,a=7,b=373,e=2,f=4,masks=[3242,17600,1642,31740]),dict(N=12692,a=19,b=167,e=6,f=1,masks=[5480,6252,1740,62]),dict(N=12692,a=19,b=167,e=6,f=2,masks=[291670,129848,102314,246760])]
def cat(q,e):
 g=int(sp.primitive_root(q));c=np.zeros(q,dtype=np.int64);x=1
 for i in range(q-1):c[x]=i%e+1;x=x*g%q
 assert x==1 and np.all(c[1:]>0)
 return c,g

def validate(r,build=False):
 N,a,b,e,f=[r[k] for k in ('N','a','b','e','f')];p=a*b;assert N==4*p
 ca,ga=cat(a,e);cb,gb=cat(b,f);c=((f+1)*ca[:,None]+cb).ravel();W=np.array([1-2*((m>>c)&1) for m in r['masks']],dtype=np.int64).reshape(4,a,b)
 corr=[]
 for x in range(a):
  for y in range(b):corr.append(int(np.sum(W*np.roll(W,(-x,-y),axis=(1,2)))))
 assert corr[0]==N and all(x%256==0 for x in corr[1:]);r['g']=[ga,gb];r['row_sums']=W.sum(axis=(1,2)).tolist();r['correlation_histogram']={int(x):int(y) for x,y in zip(*np.unique(corr[1:],return_counts=True))};print('PASS',r,flush=True)
 if build:
  da=(np.arange(a)[None,:]-np.arange(a)[:,None])%a;db=(np.arange(b)[None,:]-np.arange(b)[:,None])%b;idx=(da[:,None,:,None]*b+db[None,:,None,:]).reshape(p,p);rev=((-np.arange(a)%a)[:,None]*b+(-np.arange(b)%b)).ravel();H=array([w[idx].astype(np.int8) for w in W.reshape(4,p)],rev);assert H.shape==(N,N) and np.all(np.abs(H)==1)
  for name,M in [('rows',H),('columns',H.T)]:np.packbits(M<0,axis=1,bitorder='little').tofile(P/f'{N}.{name}.packed')
if __name__=='__main__':
 for i,r in enumerate(records):validate(r,i<3)
 json.dump(records,open(P/'direct_certificates.json','w'),indent=2)
