"""Map the mitm4 solution (indices into distinct PAF vectors) back to orbit masks, rebuild words,
check combined PAF exactly, write gs_cyc_2292.json."""
import sys, os, json, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from orbits import gen_subgroup, orbit_cats
from search import word_from_mask
d=np.load('paf_573_5.npz'); inv=d['inv']; q=np.load('paf_573_5.npz.sol.npy')
L=573; H=gen_subgroup(L,[5]); cat=orbit_cats(L,H); assert np.array_equal(cat,d['cat'])
masks=[int(np.nonzero(inv==k)[0][0]) for k in q]
ws=[word_from_mask(cat,m) for m in masks]
S=sum(np.array([int(w@np.roll(w,-u)) for u in range(L)]) for w in ws)
ok=bool(S[0]==4*L and np.all(S[1:]%256==0))
vals,cnt=np.unique(S[1:],return_counts=True)
rec=dict(n=2292,L=L,H=sorted(H),H_gens=[5],masks=masks,ok=ok,row_sums=[int(w.sum()) for w in ws],
  nonzero_paf_dist={int(v):int(c) for v,c in zip(vals,cnt)},words=[''.join('+' if v>0 else '-' for v in w) for w in ws])
print({k:v for k,v in rec.items() if k not in('words','H')})
assert ok; json.dump(rec,open('gs_cyc_2292.json','w'),indent=1)
