import sys,itertools,math,json
import numpy as np,sympy as sp
from coupled import partitions as coupled

def factorcats(p,e,K):
 q=p**e; u=int(sp.totient(q)); g=sp.primitive_root(q)
 if g is None:return
 for d in sp.divisors(u):
  if d+1>K:continue
  h=pow(int(g),d,q); c=np.full(q,-1,dtype=int);i=0
  for x in range(q):
   if c[x]>=0:continue
   y=x
   while c[y]<0:c[y]=i;y=y*h%q
   i+=1
  if i<=K:yield c,f'{q}:{d}'

def partitions(m,K):
 fac=sp.factorint(m);x=np.arange(m);lists=[list(factorcats(p,e,K)) for p,e in fac.items()]
 for combo in itertools.product(*lists):
  k=1;c=np.zeros(m,dtype=int);desc=[]
  for (p,e),(a,s) in zip(fac.items(),combo):
   k*=int(a.max())+1
   if k>K:break
   c=c*(int(a.max())+1)+a[x%(p**e)];desc.append(s)
  if k<=K:yield c,','.join(desc)
 yield from coupled(m,K)

def search(n,K):
 m=n-1
 for c,desc in partitions(m,K):
  k=int(c.max())+1;counts=np.bincount(c,minlength=k);reps=[int(np.flatnonzero(c==i)[0]) for i in range(1,k)];tabs=np.array([np.bincount(k*c+np.roll(c,-t),minlength=k*k).reshape(k,k) for t in reps])
  # sign orientation chosen by fixing category zero +1, allow either ±1 sums
  for i in range(0,1<<(k-1),16384):
   a=np.arange(i,min(i+16384,1<<(k-1)),dtype=np.int64)*2
   w=1-2*((a[:,None]>>np.arange(k))&1);r=w@counts
   ok=np.flatnonzero((r%256==1)|(r%256==255));w=w[ok];r=r[ok];a=a[ok]
   if not len(a):continue
   good=np.ones(len(a),dtype=bool)
   for t in tabs:
    idx=np.flatnonzero(good)
    if not len(idx):break
    v=w[idx];good[idx]=np.sum((v@t)*v,axis=1)%256==255
   for j in np.flatnonzero(good):
    mask=int(a[j]);mask^=((1<<k)-1) if r[j]%256==1 else 0
    word=1-2*((mask>>c)&1);corr=[int(word@np.roll(word,t)) for t in range(1,m)]
    assert word.sum()%256==255 and all(z%256==255 for z in corr)
    return dict(n=n,desc=desc,mask=mask,category_count=k,row_sum=int(word.sum()),hist={str(x):corr.count(x) for x in set(corr)})
 return None
if __name__=='__main__':
 rem=json.load(open(str(__import__('pathlib').Path(__file__).resolve().parent/'prior_remaining_orders.json')));out={}
 for n in rem:
  a=search(n,int(sys.argv[1]));print(n,a,flush=True)
  if a:out[n]=a;json.dump(out,open(str(__import__('pathlib').Path(__file__).resolve().parent/'core_certificates.json'),'w'),indent=2)
