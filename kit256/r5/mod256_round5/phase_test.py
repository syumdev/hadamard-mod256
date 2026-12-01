import numpy as np,itertools,collections,pathlib
A=np.load(pathlib.Path(__file__).parent/'lift_base.npz');H=A['H'].astype(np.int32);bad=A['bad'];n=len(H);L=n//4;b=[0,411,488,565,642,719];cols=[np.arange(c*L+b[g],c*L+b[g+1]) for c in range(4) for g in range(5)]
# colors within each diagonal local block; constant across each color.
for g in [0,1]:
 m=b[g+1]-b[g];j=np.arange(m);color=j%3 if g==0 else (j%7+j%11)%11
 r0=b[g];part=[cols[c*5+g] for c in range(4)];V=[H[r0:r0+m][:,p]@H[r0:r0+m][:,p].T for p in part];V=np.stack(V,axis=-1);sg=np.array(list(itertools.product([-1,1],repeat=4)))
 print('group',g,'colors',max(color)+1,flush=True)
 for a in range(max(color)+1):
  for bb in range(a+1,max(color)+1):
   x=np.flatnonzero(color==a);y=np.flatnonzero(color==bb);z=np.unique(V[x[:,None],y[None,:],:].reshape(-1,4),axis=0);k=(z@sg.T)%256;good=np.flatnonzero(np.all(k==k[0],axis=0));
   if not len(good):print('INCOMPATIBLE',g,a,bb,'distinct local vectors',z.tolist(),flush=True);break
  else:continue
  break
 else:print('all pairs have possible local differences',flush=True)
