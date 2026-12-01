"""Exact feasibility of GS mod 256 on Z_L with words constant on orbits of H: all 2^c masks,
distinct class-PAF vectors mod 256, then check S2 ∩ -S2 (4-sums == 0)."""
import sys, os, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from search import Group, setup
from orbits import gen_subgroup, orbit_cats
from gs_big import pafs
L=int(sys.argv[1]); gens=[int(x) for x in sys.argv[2].split(',')]
G=Group([L]); H=gen_subgroup(L,gens); cat=orbit_cats(L,H)
c,sizes,Nrep,reps=setup(G,cat)
P=pafs(c,Nrep).astype(np.int64)%256
print('cats',c,'classes',len(reps),'sizes',sorted(set(sizes.tolist())))
for k in range(P.shape[1]): print('class',k,'residues',sorted(set(P[:,k].tolist()))[:20], len(set(P[:,k].tolist())))
U=np.unique(P,axis=0); print('distinct vectors',len(U))
enc=lambda V: (V*(256**np.arange(V.shape[1]))).sum(1)
s2=set()
for a in range(len(U)):
    s2.update(enc((U[a]+U[a:])%256).tolist())
neg=set()
hits=0
for v in list(s2):
    # decode
    w=[(v//256**k)%256 for k in range(P.shape[1])]
    nv=sum(((-x)%256)*256**k for k,x in enumerate(w))
    if nv in s2: hits+=1
print('pair-sum vectors',len(s2),'feasible 4-sums',hits)
