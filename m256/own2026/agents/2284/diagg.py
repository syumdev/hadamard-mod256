import sys, os, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from search import Group, setup
from orbits import gen_subgroup, orbit_cats
from gs_big import pafs
m=int(sys.argv[1]); g=int(sys.argv[2]); L=571
H=gen_subgroup(m,[g]); cat=orbit_cats(m,H); G=Group([m]); c,sizes,Nrep,reps=setup(G,cat)
P=pafs(c,Nrep,np.arange(1<<c)).astype(np.int64)%256
T=(4*(m-L))%256
print('m',m,'|H|',len(H),'cats',c,'sizes',sizes.tolist(),'classes',len(reps),'reps',reps.tolist(),'T',T)
for k in range(P.shape[1]):
    s1=np.unique(P[:,k]); s2=np.unique((s1[:,None]+s1[None,:])%256); s4=np.unique((s2[:,None]+s2[None,:])%256)
    print(k, 'single', len(s1), 'single mod 8', np.unique(s1%8).tolist(), 'T reachable', T in set(s4.tolist()), 's4 mod 16', np.unique(s4%16).tolist())
