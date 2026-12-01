import numpy as np, sys, collections
from search import *
from orbits import gen_subgroup, orbit_cats
n=129
# H: elements = 1 mod 3, order 7 mod 43
cands=[u for u in range(2,n) if u%3==1 and pow(u,7,n)==1]
print('order-7 multipliers',cands)
H=gen_subgroup(n,[cands[0]]); print(sorted(H))
cat=orbit_cats(n,H); G=Group([n])
c,sizes,Nrep,reps=setup(G,cat)
print('cats',c,'sizes',sizes.tolist(),'shift classes',len(reps),reps.tolist())
masks=masks_ok_sum(sizes); print('sum-1 words',len(masks))
P=paf_vectors(masks,Nrep,c)
print('PAF mod 4 values', np.unique(P%4), 'mod 8 per class:', [np.unique(P[:,j]%8).tolist() for j in range(P.shape[1])])
R=P%256
for j in range(R.shape[1]):
    print(j, len(np.unique(R[:,j])))
np.save('z129_masks.npy',masks); np.save('z129_paf.npy',P)
