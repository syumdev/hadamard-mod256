import sys, pathlib,numpy as np,collections
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'mod256_research'))
from prior_multigroup_verify import check,build
# exact M128 witness, all local masks generated internally in previous round
n=2876; g=[dict(m=411,count=1,desc='3,2,137,2',masks=[510,163,17,73]),dict(m=77,count=4,desc='7,2,11,2',masks=[486,416,121,292])]
H=build(n,check(n,g,128));H=H*H[:,0,None];rng=np.random.default_rng(111);Z=rng.integers(0,2**64,size=n,dtype=np.uint64);B=H<0
h=np.bitwise_xor.reduce(np.where(B,Z[None,:],np.uint64(0)),axis=1)
i,j=np.triu_indices(n,1);key=h[i]^h[j];idx=np.argsort(key);ks=key[idx];same=np.flatnonzero(ks[1:]==ks[:-1]);print('equal pair hashes',len(same),flush=True)
# all exact row quadruples, check ability to transform all four rows against all outside rows
D=np.rint(H.astype(np.float64)@H.astype(np.float64).T).astype(np.int64);assert np.all((D-n*np.eye(n,dtype=np.int64))%128==0)
D=(D-n*np.eye(n,dtype=np.int64))//128
print('bad edges',np.count_nonzero(D%2)//2,'bad vertices',np.count_nonzero(np.any(D%2,axis=1)),flush=True)
quads=set();a=0
while a<len(same):
 k=same[a];b=a+1
 while b<len(same) and same[b]==same[b-1]+1:b+=1
 ids=idx[k:same[b-1]+2]
 for x in range(len(ids)):
  for y in range(x):
   z=tuple(sorted((int(i[ids[x]]),int(j[ids[x]]),int(i[ids[y]]),int(j[ids[y]]))))
   if len(set(z))==4 and z not in quads and np.all(np.prod(H[list(z)],axis=0)==1):quads.add(z)
 a=b
print('closed quadruples',len(quads), 'covered rows',len(set(q for z in quads for q in z)),flush=True)
# exact obstruction to switching for one group: outside parity profiles must coincide.
S=np.array([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]],dtype=np.int64);S[:,0]*=-1
valid=[];parity_compatible=0
for z in quads:
 a=np.array(z);outside=np.ones(n,dtype=bool);outside[a]=False;E=D[a][:,outside]
 if not np.all(E%2==(E[0]%2)):continue
 parity_compatible+=1
 if np.all((S@E)%4==0) and np.all((S@D[np.ix_(a,a)]@S.T)%8==0):valid.append(z)
print('outside parity compatible',parity_compatible,'fully correctable isolated quadruples',len(valid),flush=True)
# disjoint bad edge matching => lower bound on number of rows that any fixed-row lift must replace
available=np.ones(n,dtype=bool);edges=[]
for u in range(n):
 if not available[u]:continue
 vv=np.flatnonzero(available&(D[u]%2!=0))
 if len(vv):v=int(vv[0]);available[u]=available[v]=False;edges.append((u,v))
print('disjoint bad edges',len(edges));np.savez_compressed(pathlib.Path(__file__).parent/'switch_audit.npz',matching=np.array(edges),closed=np.array(sorted(quads)),valid=np.array(valid))
