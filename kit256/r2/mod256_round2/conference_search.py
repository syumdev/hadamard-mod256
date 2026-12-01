import json,sys,numpy as np
from coresearch import partitions

def search(n,K):
 m=n//2-1
 for c,desc in partitions(m,K):
  k=int(c.max())+1;counts=np.bincount(c,minlength=k);reps=[int(np.flatnonzero(c==i)[0]) for i in range(1,k)];tabs=np.array([np.bincount(k*c+np.roll(c,-t),minlength=k*k).reshape(k,k) for t in reps]); neg=c[(-reps[0])%m] if reps else 0
  # require symmetric, tie categories under negation
  ns=[int(c[-int(np.flatnonzero(c==i)[0])%m]) for i in range(k)]
  pairs=sorted(set(min(i,ns[i]) for i in range(1,k)));ix=np.array([0]+[pairs.index(min(i,ns[i])) for i in range(1,k)])
  for i in range(0,1<<len(pairs),16384):
   a=np.arange(i,min(i+16384,1<<len(pairs)),dtype=np.int64);w=1-2*((a[:,None]>>ix)&1);w[:,0]=0;r=w@counts
   ok=np.flatnonzero(r%128==0);w=w[ok];r=r[ok];a=a[ok]
   if not len(a):continue
   good=np.ones(len(a),dtype=bool)
   for t in tabs:
    idx=np.flatnonzero(good)
    if not len(idx):break
    v=w[idx];good[idx]=np.sum((v@t)*v,axis=1)%128==127
   for j in np.flatnonzero(good):
    v=w[j];word=v[c];corr=[int(word@np.roll(word,t)) for t in range(1,m)]
    assert word.sum()%128==0 and all(z%128==127 for z in corr) and np.all(word==word[(-np.arange(m))%m])
    return dict(n=n,desc=desc,category_signs=v.tolist(),row_sum=int(word.sum()),hist={str(x):corr.count(x) for x in set(corr)})
 return None
if __name__=='__main__':
 rem=json.load(open(str(__import__('pathlib').Path(__file__).resolve().parent/'prior_remaining_orders.json')));out={}
 for n in rem:
  a=search(n,int(sys.argv[1]));print(n,a,flush=True)
  if a:out[n]=a;json.dump(out,open(str(__import__('pathlib').Path(__file__).resolve().parent/'conference_certificates.json'),'w'),indent=2)
