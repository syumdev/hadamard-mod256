import numpy as np
from wagner import *
masks=np.load('z129_masks.npy'); P=np.load('z129_paf.npy')%256
uniq={}
for i in range(len(masks)): uniq.setdefault(P[i].tobytes(),i)
idx=np.array(sorted(uniq.values())); U=P[idx]
rng=np.random.default_rng(0)
K=[0,1,2]
a,b=3,5; v=(U[a,K]+U[b,K])%256
I1,J1=pairs_with(U,K,v); print('pairs per side',len(I1))
# per-class value sets
for j in range(U.shape[1]):
    vals,cnt=np.unique(U[:,j],return_counts=True); print(j, dict(zip(vals.tolist(),cnt.tolist())))
# planted
T=(U[10]+U[20]+U[30]+U[40])%256
print(wagner(U,T,K,rng,tries=50))
# reachable residues of 4-sums per class
for j in range(U.shape[1]):
    s=set(U[:,j].tolist()); s2={(x+y)%256 for x in s for y in s}; s4={(x+y)%256 for x in s2 for y in s2}
    print(j, sorted(s4)[:40], len(s4))
