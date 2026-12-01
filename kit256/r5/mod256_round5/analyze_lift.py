import sys,pathlib,numpy as np,collections
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'mod256_research'));from prior_multigroup_verify import build,check
n=2876;L=n//4;g=[dict(m=411,count=1,desc='3,2,137,2',masks=[510,163,17,73]),dict(m=77,count=4,desc='7,2,11,2',masks=[486,416,121,292])];H=build(n,check(n,g,128));G=np.rint(H.astype(float)@H.astype(float).T).astype(np.int64);bad=G%256!=0;np.fill_diagonal(bad,False);bounds=[0,411,488,565,642,719]
for c in range(4):
 for a in range(5):
  l=c*L+bounds[a];r=c*L+bounds[a+1];m=r-l;T=bad[l:l+m,l:l+m];bb=T[0];print('c,g',c,a,'shift counts',collections.Counter((int(t%(3 if m==411 else 7)==0),int(t%(137 if m==411 else 11)==0)) for t in np.flatnonzero(bb)), 'circulant',all(np.array_equal(T[i],np.roll(bb,i)) for i in range(m)))
np.savez_compressed(pathlib.Path(__file__).parent/'lift_base.npz',H=H,bad=bad)
