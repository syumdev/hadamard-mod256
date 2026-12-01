import numpy as np,sympy as sp,itertools as it,json,pathlib,sys
P=pathlib.Path(__file__).parent
orders=[4076,5884,7148,7388,7628]
# cyclic orbits under multiplicative subgroups of each prime power factor

def primecat(q,e):
 g=int(sp.primitive_root(q));c=np.full(q,-1,int);idx=0
 for a in range(q):
  if c[a]>=0:continue
  z=a
  while c[z]<0:c[z]=idx;z=z*pow(g,e,q)%q
  idx+=1
 return c

def partitions(p,limit=11):
 qs=[int(q**e) for q,e in sp.factorint(p).items()];x=np.arange(p);seen=set()
 for es in it.product(*[[int(i) for i in sp.divisors(sp.totient(q)) if i<=2*limit] for q in qs]):
  c=np.zeros(p,int)
  for q,e in zip(qs,es):
   cc=primecat(q,e);c=c*(max(cc)+1)+cc[x%q]
  c=np.minimum(c,c[(-x)%p]);_,c=np.unique(c,return_inverse=True);m=max(c)+1
  if m>limit or m<3 or c.tobytes() in seen:continue
  seen.add(c.tobytes());yield qs,es,c

def catalog(p,c):
 m=max(c)+1;w=np.bincount(c);reps=np.array([np.flatnonzero(c==i)[0] for i in range(1,m)]);x=np.arange(p);T=np.array([np.bincount(m*c+c[(x+j)%p],minlength=m*m).reshape(m,m) for j in reps]);D={}
 vals=np.array([1,0,-1,0]);imgs=np.array([0,1,0,-1]);
 for st in range(0,4**(m-1),8192):
  ids=np.arange(st,min(st+8192,4**(m-1)),dtype=np.int64);a=np.column_stack((np.zeros(len(ids),int),((ids[:,None]>>(2*np.arange(m-1)))&3)))
  r=vals[a]@w;z=imgs[a]@w;ok=np.isin(r%64,[1,63])&(z%64==0)
  if not ok.any():continue
  a=a[ok];r=r[ok];z=z[ok];flip=r%64==63;a[flip]=(a[flip]+2)%4;r[flip]*=-1;z[flip]*=-1;v=vals[a];u=imgs[a]
  # exact real autocorr, symmetric word so imaginary part identically zero
  C=np.einsum('bi,tij,bj->bt',v,T,v,optimize=True)+np.einsum('bi,tij,bj->bt',u,T,u,optimize=True)
  S=((p-C)%128).astype(np.uint8);par=((r-1)//64)%2;pb=(z//64)%2
  for i in range(len(a)):
   key=(S[i].tobytes(),int(par[i]),int(pb[i]));D.setdefault(key,a[i].tolist())
 return D

def pair(D,s):
 for (sig,a,b),word in D.items():
  other=bytes((s-x)%128 for x in sig)
  if (other,b,a) in D:return word,D[(other,b,a)]
 return None
if __name__=='__main__':
 out={};lim=int(sys.argv[1]) if len(sys.argv)>1 else 10
 ps=sorted({p for n in orders for p in range(65,n//4+1,64) if sp.isprime((n-4*(p-1))//2-1)})
 for p in ps:
  tg=[(n,n-4*(p-1)) for n in orders if n not in out and sp.isprime((n-4*(p-1))//2-1)]
  if not tg:continue
  for qs,es,c in partitions(p,lim):
   D=catalog(p,c);print('cat',p,es,max(c)+1,len(D),flush=True)
   for n,seed in tg:
    if n in out:continue
    z=pair(D,seed//2%128)
    if z:
     rec=dict(N=n,seed=seed,p=p,qs=qs,es=es,categories=c.tolist(),phase_masks=z);out[n]=rec;print('FOUND',n,seed,p,es,flush=True);json.dump(out,open(P/'complex_candidates.json','w'),indent=2)
