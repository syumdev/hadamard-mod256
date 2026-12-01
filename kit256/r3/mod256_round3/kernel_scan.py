from product import *
import collections
pows=np.array(list(itertools.product(range(2),repeat=3)),dtype=np.int64)
orders=json.load(open('prior_remaining_orders.json'))
results=collections.defaultdict(dict);counts=collections.Counter()
for l in open('allwordsresults'):
 q,d,*m=l.split();q,e,g=map(int,d.split(':'));m=tuple(map(int,m))
 if q not in [191,223,233,311,373,149,193]:continue
 w=words(q,e,g,m); reps=[pow(g,i,q) for i in range(e)];b=w*np.array([1,-1,-1,-1]);
 for side in range(2):
  D=np.array([(qmul(w,np.roll(b,-s,axis=0)) if side==0 else qmul(np.roll(b,-s,axis=0),w)).sum(axis=0)[1:] for s in reps]);assert np.all(D%4==0)
  if not D.any():continue
  D//=4;counts[q,'tested']+=1
  v=pows[(pows.sum(axis=1)%2==1)&np.all((pows@D.T)%2==0,axis=1)]
  for j in range(1,6):
   if not len(v):break
   v=(v[:,None,:]+(1<<j)*pows[None,:,:]).reshape(-1,3);v=v[np.all(v@D.T%(1<<(j+1))==0,axis=1)]
  if len(v):
   counts[q,'odd kernel']+=1
   v=np.where(v>32,v-64,v);vs=np.abs(v).sum(axis=1);minimum=int(vs.min());key=(minimum,tuple(sorted(map(int,abs(v[vs.argmin()])))))
   results[q].setdefault(key,{'e':e,'g':g,'masks':m,'side':side,'D':D.tolist(),'minimum_vector':v[vs.argmin()].tolist()})
print(counts)
for q,r in results.items():print(q,list(r))
(ROOT/'modular_kernel_results.json').write_text(json.dumps({q:[dict(minimum=k[0],direction=k[1],**v) for k,v in r.items()] for q,r in results.items()}))
