import numpy as np
from search import Group, setup
from orbits import gen_subgroup, orbit_cats
from gs_big import pafs
L=179; m=178; G=Group([m]); H=gen_subgroup(m,[39]); cat=orbit_cats(m,H)
c,sizes,Nrep,reps=setup(G,cat)
masks=np.arange(1<<c); P=pafs(c,Nrep,masks).astype(np.int64)
rs=((1-2*((masks[:,None]>>np.arange(c)[None,:])&1))@sizes)
print('reps',reps.tolist())
for r in [0,2,-2,64,66,62]:
    sel=np.nonzero(rs==r)[0]
    print(r,len(sel),[sorted(set((P[sel,j]%16).tolist())) for j in range(P.shape[1])])
