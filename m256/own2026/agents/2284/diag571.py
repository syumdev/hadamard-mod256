import sys, os, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from search import Group, setup
from orbits import gen_subgroup, orbit_cats
from gs_big import pafs
L=571; g=int(sys.argv[1])
H=gen_subgroup(L,[g]); cat=orbit_cats(L,H); G=Group([L]); c,sizes,Nrep,reps=setup(G,cat)
masks=np.arange(1<<c) if c<=20 else np.random.default_rng(1).integers(0,1<<c,size=1<<18)
P=pafs(c,Nrep,masks).astype(np.int64)
print('|H|',len(H),'cats',c,'classes',len(reps))
print('single PAF mod 8 values', np.unique(P%8), 'mod 16', np.unique(P%16)[:10])
rng=np.random.default_rng(0); Q=rng.integers(0,len(masks),size=(400000,4))
S=(P[Q[:,0]]+P[Q[:,1]]+P[Q[:,2]]+P[Q[:,3]])%256
print('frac class0 zero', np.mean(S[:,0]==0), '1/64=',1/64)
for k in range(1,min(4,S.shape[1])+1): print(k, np.mean(np.all(S[:,:k]==0,axis=1)))
print('residues mod 16 of combined class0:', np.unique(S[:,0]%16, return_counts=True))
