"""Exact search for reflected four-shift character sign functions, order2876."""
import numpy as np
from pathlib import Path
p=719;x=np.arange(p);chi=np.full(p,-1,dtype=np.int64);chi[0]=0;chi[(x[1:]**2)%p]=1
ALL=(1<<p)-1; sig={}
import sys
for r in range(int(sys.argv[1]),int(sys.argv[2])):
 F=np.stack([chi[(x-a)%p] for a in [1,-1,r,-r]],axis=1)
 # reflection x -> -x, choose canonical feature orbit. No FFT.
 F2=F[(-x)%p];g=(F+1)@np.array([1,3,9,27]);h=(F2+1)@np.array([1,3,9,27]);_,cat=np.unique(np.minimum(g,h),return_inverse=True)
 d=int(cat.max())+1
 basis=[sum(1<<int(i) for i in np.flatnonzero(cat==j)) for j in range(d)]
 for m in range(0,1<<d,2):
  w=sum(basis[j] for j in range(d) if m>>j&1)
  S=bytes((-(w^(((w<<t)&ALL)|(w>>(p-t)))).bit_count()//2)%32 for t in range(1,(p+1)//2))
  sig.setdefault(S,(r,m,w))
 print('r',r,'categories',d,'unique signatures',len(sig),flush=True)
C=np.array([np.frombuffer(s,dtype=np.uint8) for s in sig],dtype=np.uint8);data=list(sig.values());n=len(C)
cols=np.random.default_rng(1234).choice(C.shape[1],10,replace=False);lanes=np.uint64(1)<<np.arange(0,60,6,dtype=np.uint64);mask=np.uint64(31)*lanes.sum();code=(C[:,cols].astype(np.uint64)*lanes).sum(axis=1)
i,j=np.triu_indices(n);i=i.astype(np.int32);j=j.astype(np.int32);keys=(code[i]+code[j])&mask
order=np.argsort(keys);keys=keys[order];i=i[order];j=j[order];del order
print('total unique',n,'pairs',len(keys),flush=True)
count=0
for a in range(0,len(keys),1<<20):
 b=min(a+(1<<20),len(keys));want=(np.uint64(49)*lanes.sum()-keys[a:b])&mask;lo=np.searchsorted(keys,want);hi=np.searchsorted(keys,want,side='right')
 for k in np.flatnonzero(hi>lo):
  for l in range(lo[k],hi[k]):
   if l<a+k:continue
   count+=1;ix=[i[a+k],j[a+k],i[l],j[l]]
   if np.all((C[ix].astype(int).sum(axis=0)+p)%32==0):
    W=np.array([[1-2*((data[h][2]>>t)&1) for t in range(p)] for h in ix]);assert all(np.sum(W*np.roll(W,t,axis=1))%128==0 for t in range(1,p))
    np.save(Path(__file__).with_name('mod128_2876_reflected_words.npy'),W);print('SAT',[data[h][:2] for h in ix],flush=True);quit()
print('UNSAT exact reflection union, matched',count,flush=True)
