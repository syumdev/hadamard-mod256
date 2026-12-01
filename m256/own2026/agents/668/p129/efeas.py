# Necessary condition for a t=4 GS/developed patch on Z_129 (balanced words): the set E of shifts with
# combined PAF -152 has |E|=54, is symmetric, and S(chi)=412-256*Re E^(chi) >= 0 for chi!=1.
# Also t=2 (two balanced words): |E|=52, S=156-256*Re E^(chi) >=0.  Local search on max_chi Re E^.
import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0)
p=129; size=int(sys.argv[1]); B={54:412/256,52:156/256}[size]
pairs=[(u,p-u) for u in range(1,65)]
F=np.cos(2*np.pi*np.outer(np.arange(1,p),np.arange(1,65))/p)*2  # chi index k=1..128, pair u
best=1e9
for rep in range(200):
    S=rng.choice(64,size//2,replace=False); x=np.zeros(64);x[S]=1
    val=F@x; cur=val.max()
    T=1.0
    for it in range(20000):
        i=rng.choice(np.nonzero(x)[0]); j=rng.choice(np.nonzero(1-x)[0])
        nv=val-F[:,i]+F[:,j]; nm=nv.max()
        if nm<cur or rng.random()<np.exp((cur-nm)/T):
            x[i]=0;x[j]=1;val=nv;cur=nm
        T*=0.9997
    best=min(best,cur)
print("size",size,"bound",B,"best max ReE^",best)
