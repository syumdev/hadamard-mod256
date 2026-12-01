import numpy as np, itertools, collections, sympy as sp, json, sys
from pathlib import Path
from mod128_two_core_product_search import cyclic_partition
L=719; M=128; ROOT=Path(__file__).resolve().parent

def partitions(v,maxcats=9):
 if v==1:yield [np.zeros(1,dtype=int)];return
 opts=[]
 for p,e in sp.factorint(v).items():
  P=[];seen=set()
  for d in sp.divisors(int(sp.totient(p**e))):
   
   if p==2 and e>=3:
    if d!=1:continue
    c=np.zeros(p**e,dtype=np.int64)
    for j in range(e):c[np.arange(2**j,2**e,2**(j+1))]=j+1
   else:c=cyclic_partition(p,e,d)
   if c.max()+1>maxcats:continue
   k=c.tobytes()
   if k not in seen:seen.add(k);P.append(c)
  opts.append(P)
 for cs in itertools.product(*opts):
  if np.prod([c.max()+1 for c in cs])<=maxcats:yield cs

def canonical(r):return min(tuple(sorted((x-a)%128 for x in r)) for a in r)

def local(v,cs):
 cat=np.zeros(v,dtype=np.int64);x=np.arange(v)
 for c in cs:cat=cat*(int(c.max())+1)+c[x%len(c)]
 d=int(cat.max())+1
 W=np.bincount(cat,minlength=d);V=1-2*((np.arange(0,1<<d,2)[:,None]>>np.arange(d))&1)
 r=V@W
 ts=[];seen=set()
 for t in range(1,v):
  T=np.bincount(cat*d+np.roll(cat,t),minlength=d*d).reshape(d,d);T=T+T.T;k=T.tobytes()
  if k not in seen:seen.add(k);ts.append(T)
 C=np.stack([np.sum((V@A)*V,axis=1)//2%128 for A in ts],axis=1) if ts else np.zeros((len(V),0),dtype=int)
 pool={}
 for i in range(len(V)):
  for sg in [1,-1]:pool[(tuple(C[i]),int(sg*r[i]%128))]=(2*i,sg)
 rows=list(pool);data=list(pool.values());pairs=collections.defaultdict(dict)
 for i,(c,a) in enumerate(rows):
  for j in range(i,len(rows)):
   d,b=rows[j];k=bytes((x+y)%128 for x,y in zip(c,d));rr=tuple(sorted((a,b)));pairs[k].setdefault(rr,(i,j))
 out={};target=(4*v-60)%128
 for k,P in pairs.items():
  want=bytes((target-x)%128 for x in k)
  if want not in pairs or want<k:continue
  for a,ij in P.items():
   for b,kl in pairs[want].items():
    r=tuple(sorted(a+b));key=(canonical(r),(sum(r)-4*v)%128)
    if key not in out:out[key]=(cat.tolist(),[data[i] for i in (*ij,*kl)],r)
 return out

def check(vs,records):
 words=[];ref=None
 for cat,ids,_ in records:
  cat=np.array(cat,dtype=int);V=np.array([sg*(1-2*((m>>cat)&1)) for m,sg in ids]);r=V.sum(axis=1)%128
  if ref is None:ref=r;words.append(V);continue
  for perm in itertools.permutations(range(4)):
   a=r[list(perm)]
   if np.all((a-ref)%128==(a[0]-ref[0])%128):words.append(V[list(perm)]);break
  else:raise AssertionError((r,ref))
 print('FOUND sizes',vs,'row sums',[w.sum(axis=1).tolist() for w in words],flush=True)
 (ROOT/'mod128_2876_multigroup_witness.json').write_text(json.dumps({'sizes':vs,'words':[w.tolist() for w in words],'records':records}))
 A=[];L=sum(vs)
 for k in range(4):
  B=np.ones((L,L),dtype=np.int64);start=0
  for p,w in zip(vs,words):
   B[start:start+p,start:start+p]=np.array([np.roll(w[k],i) for i in range(p)]);start+=p
  A.append(B)
 I=np.eye(L,dtype=np.int64);G=sum(x@x.T for x in A);assert np.all((G-4*L*I)%128==0)
 for i in range(4):
  for j in range(i):assert np.all((A[i]@A[j]-A[j]@A[i])%128==0) and np.all((A[i]@A[j].T-A[j].T@A[i])%128==0)
 R=np.zeros((L,L),dtype=np.int64);start=0
 for p in vs:R[start:start+p,start:start+p]=np.eye(p,dtype=np.int64)[(-np.arange(p))%p];start+=p
 a,b,c,d=A;H=np.block([[a,-b@R,-c@R,-d@R],[b@R,a,-d.T@R,c.T@R],[c@R,d.T@R,a,-b.T@R],[d@R,-c.T@R,b.T@R,a]])
 assert np.all(abs(H)==1);np.savez_compressed(ROOT/'mod128_2876_multigroup.npz',H=H.astype(np.int8),sizes=vs)
 from collections import Counter
 packed=[int.from_bytes(row.tobytes(),'little') for row in np.packbits(H<0,axis=1)];C=Counter()
 for i,x in enumerate(packed):
  for y in packed[:i]:C[len(H)-2*(x^y).bit_count()]+=1
 assert all(x%128==0 for x in C);print('FULL WITNESS',sum(C.values()),dict(sorted(C.items())),flush=True)
 (ROOT/'mod128_2876_multigroup_witness.json').write_text(json.dumps({'sizes':vs,'words':[w.tolist() for w in words]}))

def run(maxcats):
 catalog=collections.defaultdict(dict);byv={};cnt=0
 for v in range(1,L):
  res={}
  for cs in partitions(v,maxcats):res.update(local(v,cs));cnt+=1
  byv[v]=res
  for key,rec in res.items():
   canon,r=key;other=L-v;want=(canon,(-4*L-r)%128)
   if other in byv and want in byv[other]:check([v,other],[rec,byv[other][want]]);return
   if (2*r+4*L)%128==0:catalog[key][v]=rec
  if v%50==0:print('v',v,'partitions',cnt,'keys',len(catalog),flush=True)
 print('partitions',cnt,'multi keys',len(catalog),'two-group none',flush=True)
 for key,d in catalog.items():
  reach={0:[]}
  for n in range(1,L+1):
   for p in d:
    if n-p in reach:reach[n]=reach[n-p]+[p];break
  if L in reach:check(reach[L],[d[p] for p in reach[L]]);return
 print('NO WITNESS',flush=True)
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 9)
