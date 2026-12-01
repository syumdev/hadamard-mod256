from complex_search import *
import time

def part(p,lim=11):
 qs=[int(q**e) for q,e in sp.factorint(p).items()];x=np.arange(p);seen=set()
 for es in it.product(*[[int(i) for i in sp.divisors(sp.totient(q)) if i<=2*lim] for q in qs]):
  raw=np.zeros(p,int)
  for q,e in zip(qs,es):
   cc=primecat(q,e);raw=raw*(max(cc)+1)+cc[x%q]
  for sym in (False,True):
   c=np.minimum(raw,raw[(-x)%p]) if sym else raw;_,c=np.unique(c,return_inverse=True);m=max(c)+1
   if m>lim or m<3 or c.tobytes() in seen:continue
   seen.add(c.tobytes());yield qs,es,c,sym

def catalog2(p,c):
 m=max(c)+1;w=np.bincount(c);x=np.arange(p);reps=np.array([np.flatnonzero(c==i)[0] for i in range(1,m)]);T=np.array([np.bincount(m*c+c[(x+j)%p],minlength=m*m).reshape(m,m) for j in reps]);D={};vals=np.array([1,0,-1,0]);imgs=np.array([0,1,0,-1]);sym=np.array_equal(c,c[(-x)%p]);l=len(reps)
 for st in range(0,4**(m-1),16384):
  ids=np.arange(st,min(st+16384,4**(m-1)),dtype=np.int64);a=np.column_stack((np.zeros(len(ids),int),((ids[:,None]>>(2*np.arange(m-1)))&3)))
  r=vals[a]@w;z=imgs[a]@w;ok=np.isin(r%64,[1,63])&(z%64==0)
  if not ok.any():continue
  a=a[ok];r=r[ok];z=z[ok];flip=r%64==63;a[flip]=(a[flip]+2)%4;r[flip]*=-1;z[flip]*=-1;v=vals[a];u=imgs[a]
  C=np.einsum('bi,tij,bj->bt',v,T,v,optimize=True)+np.einsum('bi,tij,bj->bt',u,T,u,optimize=True);S=((p-C)%128).astype(np.uint8)
  if not sym:
   I=np.einsum('bi,tij,bj->bt',u,T,v,optimize=True)-np.einsum('bi,tij,bj->bt',v,T,u,optimize=True);S=np.concatenate((S,(-I%128).astype(np.uint8)),1)
  else:S=np.concatenate((S,np.zeros_like(S)),1)
  par=((r-1)//64)%2;pb=(z//64)%2
  for i in range(len(a)):D.setdefault((S[i].tobytes(),int(par[i]),int(pb[i])),a[i].tolist())
 return D,l

if __name__=='__main__':
 out={};lim=int(sys.argv[1]) if len(sys.argv)>1 else 11
 ps=sorted({p for n in orders for t in [1,2] for p in range(65,n//(2*t)+1,64) if (t*(p-1))%128==0 and sp.isprime((n-2*t*(p-1))//2-1)})
 for p in ps:
  tg=[(n,n-2*t*(p-1),t) for n in orders for t in (1,2) if n not in out and (t*(p-1))%128==0 and sp.isprime((n-2*t*(p-1))//2-1)]
  if not tg:continue
  for qs,es,c,sym in part(p,lim):
   D,l=catalog2(p,c);print('cat',p,es,sym,max(c)+1,len(D),flush=True)
   for n,seed,t in tg:
    if n in out:continue
    target=bytes([seed//2%128]*l+[0]*l);z=None
    if t==1:
     if (target,0,0) in D:z=[D[(target,0,0)]]
    else:
     for (sig,a,b),word in D.items():
      other=bytes((x-y)%128 for x,y in zip(target,sig))
      if (other,b,a) in D:z=[word,D[(other,b,a)]];break
    if z:
     rec=dict(N=n,seed=seed,p=p,t=t,qs=qs,es=es,categories=c.tolist(),phase_masks=z);out[n]=rec;print('FOUND',n,seed,p,t,es,flush=True);json.dump(out,open(P/'complex_extended_candidates.json','w'),indent=2)
