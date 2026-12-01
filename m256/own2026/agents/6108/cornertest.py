import sys, numpy as np, time
sys.path.insert(0,'../..')
from build_dyadic import paley
from corner_dfs import find_c
kind,q,t,f=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
H=paley(kind,q); rng=np.random.default_rng(1)
# random pattern: f fixed entries per row/col (union of f random permutations, roughly)
free=np.ones((t,t),bool)
for k in range(f):
    while True:
        p=rng.permutation(t)
        if all(free[i,p[i]] for i in range(t)): break
    for i in range(t): free[i,p[i]]=False
P=rng.choice([-1,1],size=(t,t))
t0=time.time(); sol=find_c(H,P,free,seed=3,maxnodes=200000,timeout=600)
print(kind,q,t,f,'found' if sol else 'none',round(time.time()-t0,1))
