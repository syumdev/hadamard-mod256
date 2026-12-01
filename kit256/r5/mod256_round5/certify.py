import numpy as np,sympy as sp,json,pathlib
from verify import replay
root=pathlib.Path(__file__).parent
cert=[]
for l in (root/'allresults').read_text().splitlines():
 p,e,*m=map(int,l.split());g=int(sp.primitive_root(p));c=np.zeros(p,dtype=np.int64);x=1
 for j in range(p-1):c[x]=1+j%e;x=x*g%p
 W=1-2*((np.array(m)[:,None]>>c)&1);C=np.array([np.sum(W*np.roll(W,t,axis=1)) for t in range(1,p)])
 a=dict(order=4*p,p=p,e=e,primitive_root=g,masks=m,row_sums=W.sum(axis=1).tolist(),correlation_histogram={str(int(v)):int(k) for v,k in zip(*np.unique(C,return_counts=True))});replay(a);cert.append(a)
json.dump(cert,open(root/'new_certificates.json','w'),indent=2)
prior=json.load(open(root/'prior_remaining_orders.json'));json.dump(sorted(set(prior)-{x['order'] for x in cert}),open(root/'remaining_orders.json','w'),indent=2)
