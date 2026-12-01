# SA for e: symmetric Z_m\{0} -> [lo,hi] integers, sum E, maximize min_chi S(chi)=base+256*e^(chi).
import numpy as np, sys
m,base,E,lo,hi,seed=[int(x) for x in sys.argv[1:7]]
rng=np.random.default_rng(seed); P=(m-1)//2
F=2*np.cos(2*np.pi*np.outer(np.arange(1,m),np.arange(1,P+1))/m)
best=-1e9
for rep in range(30):
    e=np.zeros(P,int)
    tot=E//2
    while e.sum()!=tot:
        i=rng.integers(P)
        if e.sum()>tot and e[i]>lo: e[i]-=1
        elif e.sum()<tot and e[i]<hi: e[i]+=1
    val=base+256*(F@e); cur=val.min(); T=50.0
    for it in range(40000):
        i,j=rng.integers(P,size=2)
        if i==j or e[i]>=hi or e[j]<=lo: continue
        nv=val+256*(F[:,i]-F[:,j]); nm=nv.min()
        if nm>=cur or rng.random()<np.exp((nm-cur)/T):
            e[i]+=1;e[j]-=1;val=nv;cur=nm
        T*=0.9998
    best=max(best,cur)
print(m,base,E,"best min S",round(best,2))
