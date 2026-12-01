import sys, os, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from search import Group, setup
from orbits import gen_subgroup, orbit_cats
from gs_big import pafs
L=int(sys.argv[1]); gens=[int(x) for x in sys.argv[2].split(',')]
H=gen_subgroup(L,gens); cat=orbit_cats(L,H); c,sizes,Nrep,reps=setup(Group([L]),cat)
P=(pafs(c,Nrep,np.arange(1<<c,dtype=np.int64))%256).astype(np.uint8)
U,inv=np.unique(P,axis=0,return_inverse=True)
print('cats',c,'classes',P.shape[1],'distinct',len(U))
for j in range(P.shape[1]): print(j, sorted(set((P[:,j]%8).tolist())), len(set(P[:,j].tolist())))
np.savez(f'paf_{L}_{gens[0]}.npz',U=U,inv=inv.ravel().astype(np.int32),cat=cat)
