import numpy as np,sympy as sp,itertools as it,json,pathlib,sys
from complex_search import primecat
P=pathlib.Path(__file__).parent
orders=[4076,5884,7148,7388,7628]

def parts(p,lim):
 qs=[int(q**e) for q,e in sp.factorint(p).items()];x=np.arange(p);seen=set()
 for es in it.product(*[[int(i) for i in sp.divisors(sp.totient(q)) if i<=lim] for q in qs]):
  c=np.zeros(p,int)
  for q,e in zip(qs,es):
   cc=primecat(q,e);c=c*(max(cc)+1)+cc[x%q]
  _,c=np.unique(c,return_inverse=True);k=max(c)+1
  if k>lim or k<3 or c.tobytes() in seen:continue
  seen.add(c.tobytes());yield qs,es,c

def catalog(w,c):
 k=max(c)+1;weight=np.bincount(c);x=np.arange(w);neg=c[(-x)%w];reps=np.array([i for i in range(1,k) if i<=neg[np.flatnonzero(c==i)[0]]]);sh=np.array([np.flatnonzero(c==i)[0] for i in reps]);T=np.array([np.bincount(k*c+c[(x+j)%w],minlength=k*k).reshape(k,k) for j in sh]);
 A={};B={};Z={};F={}
 # zero-at-zero: fix first nonzero category sign +1. binary: fix zero sign +1.
 for st in range(0,1<<(k-1),8192):
  ids=np.arange(st,min(st+8192,1<<(k-1)),dtype=np.int64);v=1-2*((ids[:,None]>>np.arange(k-1))&1);v=np.column_stack((np.zeros(len(ids),int),v));s=v@weight
  # zero sign symmetry: only first category +1
  ix=(v[:,1]==1);vz=v[ix];iz=ids[ix];sz=s[ix];C=np.einsum('bi,tij,bj->bt',vz,T,vz,optimize=True)%128
  for i in range(len(iz)):
   sig=bytes(C[i].astype(np.uint8));Z.setdefault(sig,int(iz[i]));
   if sz[i]%128==0:A.setdefault(sig,int(iz[i]))
  v[:,0]=1;C=np.einsum('bi,tij,bj->bt',v,T,v,optimize=True)%128
  for i in range(len(ids)):F.setdefault(bytes(C[i].astype(np.uint8)),int(ids[i]))
 return A,Z,F,len(sh)

def solve(A,Z,F,d):
 if not A:return None
 low={}
 for s,m in A.items():low.setdefault(bytes(x%64 for x in s),[]).append((s,m))
 targets={}
 for sig,mask in A.items():
  want=bytes((-2-x)%64 for x in sig)
  for s,m in low.get(want,[]):
   t=bytes((-2-x-y)%128 for x,y in zip(sig,s));targets.setdefault(t,(mask,m))
 if not targets:return None
 print('  targets',len(targets),'A',len(A),'Z',len(Z),'F',len(F),flush=True)
 # choose smaller side for direct matching; cap huge searches
 if len(targets)*min(len(Z),len(F))>20_000_000:return None
 if len(Z)<len(F):
  for t,(a,b) in targets.items():
   for s,m in Z.items():
    want=bytes((x-y)%128 for x,y in zip(t,s))
    if want in F:return [a,b,m,F[want]]
 else:
  for t,(a,b) in targets.items():
   for s,m in F.items():
    want=bytes((x-y)%128 for x,y in zip(t,s))
    if want in Z:return [a,b,Z[want],m]
 return None
if __name__=='__main__':
 out={};lim=int(sys.argv[1]) if len(sys.argv)>1 else 17
 for N in orders:
  w=(N-4)//8
  for qs,es,c in parts(w,lim):
   print('part',N,w,es,max(c)+1,flush=True);A,Z,F,d=catalog(w,c);z=solve(A,Z,F,d)
   if z:
    out[N]=dict(N=N,w=w,qs=qs,es=es,categories=c.tolist(),masks=z);print('FOUND',N,es,z,flush=True);json.dump(out,open(P/'bordered_candidates.json','w'),indent=2);break
