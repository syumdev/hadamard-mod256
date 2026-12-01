import numpy as np, sys, json
from search import *
from orbits import gen_subgroup, orbit_cats
from wagner import wagner
n=129; G=Group([n])
H=gen_subgroup(n,[4]); cat=orbit_cats(n,H)
c,sizes,Nrep,reps=setup(G,cat)
masks=np.load('z129_masks.npy'); P=np.load('z129_paf.npy')%256
uniq={}
for i in range(len(masks)): uniq.setdefault(P[i].tobytes(),i)
idx=np.array(sorted(uniq.values())); U=P[idx]
print('distinct',len(U),flush=True)
rng=np.random.default_rng(1)
res={}
for a in [int(x) for x in sys.argv[1].split(',')]:
    T=np.full(U.shape[1],(4-a)%256)
    sol,it=wagner(U,T,[0,1,2],rng,tries=int(sys.argv[2]) if len(sys.argv)>2 else 100)
    if sol:
        m=[int(masks[idx[x]]) for x in sol[0]]
        ws=[word_from_mask(cat,b) for b in m]
        ok,info=verify_words(G,ws,4,a)
        print('residue',a,'tries',it,'masks',m,ok,info,flush=True)
        res[a]=dict(group='Z129',H=sorted(H),t=4,a=a,masks=m,ok=ok,info=info,cats=cat.tolist())
    else: print('residue',a,'none after',it,flush=True)
json.dump(res,open('z129_rank4_'+sys.argv[1].replace(',','_')+'.json','w'),indent=1)
