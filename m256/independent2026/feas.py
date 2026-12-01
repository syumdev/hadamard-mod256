"""Exact 2-adic feasibility of a single-group orbit GS target (all quadruples, reduced mod 2^j)."""
import numpy as np, sys
from search import Group, setup
from orbits import gen_subgroup, orbit_cats
from gs_big import pafs
from modfeas import reach
L=int(sys.argv[1]); g=int(sys.argv[2]); T0=int(sys.argv[3]) if len(sys.argv)>3 else 0
G=Group([L]); H=gen_subgroup(L,[g]); cat=orbit_cats(L,H)
c,sizes,Nrep,reps=setup(G,cat)
masks=np.arange(1<<c) if c<=21 else np.unique(np.random.default_rng(1).integers(0,1<<c,size=1<<21))
P=pafs(c,Nrep,masks).astype(np.int64)
T=np.full(P.shape[1],T0%256)
A=np.arange(len(masks))
for mod in (8,16,32,64,128,256):
    print(L,g,'mod',mod,reach(P,[A]*4,T,mod),flush=True)
