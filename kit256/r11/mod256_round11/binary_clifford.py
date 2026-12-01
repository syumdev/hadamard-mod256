from complex_search import *
from scipy.optimize import milp,Bounds,LinearConstraint

def cat(p,c):
 k=max(c)+1;x=np.arange(p);w=np.bincount(c);reps=np.array([np.flatnonzero(c==i)[0] for i in range(1,k)]);T=np.array([np.bincount(k*c+c[(x+j)%p],minlength=k*k).reshape(k,k) for j in reps]);D={}
 for st in range(0,1<<k,8192):
  ids=np.arange(st,min(st+8192,1<<k),dtype=np.int64);v=1-2*((ids[:,None]>>np.arange(k))&1);sel=(v@w==1);v=v[sel];ids=ids[sel]
  if not len(ids):continue
  S=((p-np.einsum('bi,tij,bj->bt',v,T,v,optimize=True))//4%64).astype(np.uint8)
  for i in range(len(ids)):D.setdefault(S[i].tobytes(),int(ids[i]))
 return D

def solve(D,count,target,limit=10):
 keys=list(D);d=len(keys[0]);n=len(keys);S=np.array([list(k) for k in keys],float).T;A=np.zeros((d+1,n+d));A[0,:n]=1;A[1:,:n]=S;A[1:,n:]=-64*np.eye(d);v=np.array([count]+[target]*d);cap=np.array([count]*n+[count]*d)
 z=milp(np.zeros(len(cap)),integrality=np.ones(len(cap)),bounds=Bounds(np.zeros(len(cap)),cap),constraints=LinearConstraint(A,v,v),options={'time_limit':limit})
 if z.x is None:return None
 x=np.rint(z.x).astype(int)
 if not np.array_equal(A@x,v):return None
 return [D[keys[i]] for i in np.repeat(np.arange(n),x[:n])]

if __name__=='__main__':
 p=65;out={}
 for qs,es,c in partitions(p,19):
  if max(c)+1>19:continue
  D=cat(p,c);print('cat',es,max(c)+1,len(D),flush=True)
  if not D:continue
  for r in [59,55,51,63]:
   if r in out:continue
   for special,spdef in [(0,0),(2,2),(1,1)]:
    z=solve(D,8,(r-spdef)%64,limit=2)
    if z:
     rec=dict(p=p,residue=4*r,qs=qs,es=es,categories=c.tolist(),balanced=z,special=special);out[r]=rec;print('FOUND',r,es,z,special,flush=True);json.dump(out,open(P/'binary_clifford_candidates.json','w'),indent=2);break
