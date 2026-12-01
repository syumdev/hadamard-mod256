import numpy as np, sys
from search import Group, setup
from orbits import gen_subgroup, orbit_cats
from gs_big import pafs
from modfeas import reach
L=int(sys.argv[1]); gen=int(sys.argv[2]); m=L-1
G=Group([m]); H=gen_subgroup(m,[gen]); cat=orbit_cats(m,H)
c,sizes,Nrep,reps=setup(G,cat)
masks=np.arange(1<<c); P=pafs(c,Nrep,masks).astype(np.int64)
rs=((1-2*((masks[:,None]>>np.arange(c)[None,:])&1))@sizes)
T=np.full(P.shape[1],252)
from bordered import rowsum_patterns
seen=set()
for eps,r in rowsum_patterns():
    key=tuple(sorted(r))
    if key in seen: continue
    seen.add(key)
    lists=[np.nonzero(rs%256==x)[0] for x in key]
    if any(len(l)==0 for l in lists): continue
    print(key,[ (mod,reach(P,lists,T,mod)) for mod in (8,16,32,64)],flush=True)
