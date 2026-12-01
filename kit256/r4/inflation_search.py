import numpy as np,sympy as sp,json,pathlib
p=pathlib.Path(__file__).parent
R=json.load(open(p/'prior_remaining_orders.json')); residues=set(n%256 for n in R)
found=[]
for k in range(257,max(R),256):
 if not sp.isprime(k):continue
 for d in sp.divisors(k-1):
  if d>18:break
  g=int(sp.primitive_root(k)); cat=np.zeros(k,dtype=np.int32); x=1
  for i in range(k-1):cat[x]=1+i%d;x=x*g%k
  reps=[np.flatnonzero(cat==i)[0] for i in range(1,d+1)]
  tabs=np.array([np.bincount((d+1)*cat+np.roll(cat,-int(t)),minlength=(d+1)**2).reshape(d+1,d+1) for t in reps],dtype=np.int32)
  for z in range(0,1<<(d+1),4096):
   masks=np.arange(z,min(z+4096,1<<(d+1)),dtype=np.int32)
   bits=((masks[:,None]>>np.arange(d+1))&1).astype(np.int32)
   row= k-2*(bits@np.bincount(cat,minlength=d+1)); sel=row%256==1
   bits=bits[sel];masks=masks[sel];w=1-2*bits
   if not len(w):continue
   corr=np.einsum('bi,tij,bj->bt',w,tabs,w,optimize=True)%256
   good=np.all(corr==corr[:,0,None],axis=1)
   for mask,c in zip(masks[good],corr[good,0]):
    a=int((1-c)%256)
    if a in residues:
     res=dict(k=k,d=d,g=g,mask=int(mask),residue=a,correlation=int(c));found.append(res);print(res,flush=True)
json.dump(found,open(p/'inflation_certificates.json','w'),indent=2); print('found',len(found))
