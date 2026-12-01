import numpy as np, itertools as it, sympy as sp, json, pathlib, collections
BASE=pathlib.Path(__file__).parent
orders=json.load(open(BASE/'prior_remaining_orders.json'))
M=256

def table(q,t):
 w=[1,(q-1)//2,(q-1)//2]; out=np.zeros((3,3),dtype=np.int64)
 if t==0:return np.diag(w)
 chi=1 if t==1 else -1; neg=chi*((-1)**((q-1)//2))
 out[0,t]=1;out[1 if neg==1 else 2,0]=1
 for i,s in enumerate([1,-1],1):
  for j,r in enumerate([1,-1],1):
   v=q-2-s*neg-r*chi-s*r;assert v%4==0
   out[i,j]=v//4
 assert np.all(out.sum(axis=0)==w) and np.all(out.sum(axis=1)==w)
 return out

def power(q):return len(sp.factorint(q))==1

def catalogs(a,b,mod):
 C=np.stack([np.kron(table(a,i),table(b,j)) for i,j in it.product(range(3),repeat=2)])
 w=np.diag(C[0]); m=a*b
 D={}
 for mask in range(256): # complement available; normalize row sums
  v=1-2*((mask>>np.arange(9))&1);r=int(v@w)
  if r%mod not in (1,mod-1):continue
  if r%mod==mod-1:v=-v;mask^=511;r=-r
  s=tuple((v@C@v)[1:]%256)
  D.setdefault((r%256,s),mask)
 return D

def getpatch(D,t,n,mod):
 # all word sums have same residue (either 1 or 129), so GS block-row sum difference is common 128 times a sign matrix; C has even length t.
 for r in (1,129) if mod==128 else (1,):
  W={s:m for (rr,s),m in D.items() if rr==r}
  if not W:continue
  target=(t-n)%256
  if t==2:
   for s,m in W.items():
    z=tuple((target-x)%256 for x in s)
    if z in W:return [m,W[z]],r
  if t==4:
   pairs={}
   for (s,m),(z,k) in it.combinations_with_replacement(W.items(),2):
    v=tuple((x+y)%256 for x,y in zip(s,z));q=tuple((target-x)%256 for x in v)
    if q in pairs:return [m,k,*pairs[q]],r
    pairs[v]=(m,k)
    if v==q:return [m,k,m,k],r
 return None

def seed(n):
 # exact Paley matrices constructed directly; tensor doubling not needed for odd quarter target
 if n>=4 and sp.isprime(n-1) and (n-1)%4==3:return ('I',n-1)
 if n>=4 and n%2==0 and sp.isprime(n//2-1) and (n//2-1)%4==1:return ('II',n//2-1)
 return None

results={};patches=[]
for p in range(129,max(orders)//2+1,128):
 for a in sp.divisors(p):
  b=p//a
  if a<3 or a>b or not power(a) or not power(b):continue
  D=catalogs(a,b,128)
  for t in (2,4):
   for n in sorted(set(x%256 for x in orders)):
    z=getpatch(D,t,n,128)
    if z is None:continue
    masks,r=z; patch=dict(p=p,a=a,b=b,t=t,residue=n,masks=masks,r=r);patches.append(patch)
    for N in orders:
     s=N-t*(p-1)
     if N%256==n and seed(s) and N not in results:
      results[N]=dict(N=N,s=s,seed=seed(s),**patch);print(results[N],flush=True)
json.dump(patches,open(BASE/'patch_catalog.json','w'),indent=2);json.dump(results,open(BASE/'patch_candidates.json','w'),indent=2)
print('patches',len(patches),'orders',len(results))
