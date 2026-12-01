"""Exhaustive meet-in-the-middle: 4 words on Z_L constant on H-orbits, sum of PAF == target mod 256
at all nonzero shifts (classes). Usage: mitm573.py L gens target"""
import sys, os, numpy as np, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from search import Group, setup, word_from_mask
from orbits import gen_subgroup, orbit_cats
from gs_big import pafs
L=int(sys.argv[1]); gens=[int(x) for x in sys.argv[2].split(',')]; target=int(sys.argv[3]) if len(sys.argv)>3 else 0
G=Group([L]); H=gen_subgroup(L,gens); cat=orbit_cats(L,H)
c,sizes,Nrep,reps=setup(G,cat)
masks=np.arange(1<<c,dtype=np.int64)
P=(pafs(c,Nrep,masks)%256).astype(np.int64)  # nmask x R
R=P.shape[1]; print('L',L,'|H|',len(H),'cats',c,'classes',R,flush=True)
# dedupe PAF vectors
key=lambda V: (V*(256**np.arange(R))).sum(-1) if R<=7 else None
U,inv=np.unique(P,axis=0,return_inverse=True); print('distinct PAF vecs',len(U),flush=True)
# pair sums
n=len(U); A=(U[:,None,:]+U[None,:,:])%256  # n x n x R
A=A.reshape(-1,R)
B=(target-A)%256
def enc(X):
    return np.array([hash(bytes(r.astype(np.uint8))) for r in X])
Ae=enc(A); Be=enc(B)
s=set(Ae.tolist()); hit=[i for i,b in enumerate(Be.tolist()) if b in s]
print('hits',len(hit),flush=True)
if hit:
    i=hit[0]; pos={}
    for j,a in enumerate(Ae.tolist()): pos.setdefault(a,j)
    j=pos[Be[i]]; ids=[i//n,i%n,j//n,j%n]
    ms=[int(np.nonzero(inv.ravel()==k)[0][0]) for k in ids]
    ws=[word_from_mask(cat,m) for m in ms]
    S=sum(np.array([int(w@np.roll(w,-u)) for u in range(L)]) for w in ws)
    ok=bool(np.all((S[1:]-target)%256==0)); print('masks',ms,'ok',ok, np.unique(S[1:]))
    json.dump(dict(L=L,H_gens=gens,H=sorted(H),masks=ms,ok=ok,target=target,words=[''.join('+' if v>0 else '-' for v in w) for w in ws]),open(f'mitm_{L}_{"_".join(map(str,gens))}.json','w'))
