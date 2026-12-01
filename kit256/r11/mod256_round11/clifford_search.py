from complex_search import *
from scipy.optimize import milp,Bounds,LinearConstraint

def solve(D,s,t,p,weights,limit=2.0):
 keys=list(D);d=len(keys[0][0]);n=len(keys);p0=((p-1)//64)%2
 # offdiag weights are 1 or 2; impose number of each via multiplicity variables
 types=sorted(set(weights));cols=[];meta=[]
 for i,(sig,a,b) in enumerate(keys):cols.append([1]+[0]*len(types)+[b,a]+list(sig));meta.append((0,i))
 for j,w in enumerate(types):
  for i,(sig,a,b) in enumerate(keys):cols.append([0]+[int(j==k) for k in range(len(types))]+[w*(a+p0)%2,w*b%2]+[w*x%128 for x in sig]);meta.append((w,i))
 if len(cols)>20000:return None
 A=np.array(cols,dtype=float).T;k=len(types)+1;Q=np.zeros((k+2+d,2+d));Q[k,k*0]=-2;Q[k+1,1]=-2;Q[k+2:,2:]=-128*np.eye(d);A=np.column_stack((A,Q));v=np.array([1]+[weights.count(w) for w in types]+[p0,0]+[s]*d,dtype=float)
 ub=np.array([1 if w==0 else weights.count(w) for w,i in meta]+[len(weights)+1]*(d+2),float)
 z=milp(np.zeros(len(ub)),integrality=np.ones(len(ub)),bounds=Bounds(np.zeros(len(ub)),ub),constraints=LinearConstraint(A,v,v),options={'time_limit':limit})
 if z.x is None:return None
 x=np.rint(z.x).astype(int)
 if not np.array_equal(A@x,v):return None
 return [(meta[i][0],D[keys[meta[i][1]]]) for i in np.repeat(np.arange(len(meta)),x[:len(meta)])]

if __name__=='__main__':
 out={};lim=int(sys.argv[1]) if len(sys.argv)>1 else 10
 ps=sorted({p for n in orders for t in (4,8,16,32) for p in range(65,n//(2*t)+1,64) if (t*(p-1))%128==0 and sp.isprime((n-2*t*(p-1))//2-1)})
 for p in ps:
  tg=[(n,n-2*t*(p-1),t) for n in orders for t in (4,8,16,32) if n not in out and (t*(p-1))%128==0 and sp.isprime((n-2*t*(p-1))//2-1)]
  if not tg:continue
  for qs,es,c in partitions(p,lim):
   D=catalog(p,c);print('cat',p,es,max(c)+1,len(D),flush=True)
   for n,seed,t in tg:
    if n in out:continue
    a=t.bit_length()-1
    plans=[[1]*a]
    if a>=3:plans += [[1]*(a-1-k)+[2]*k for k in range(a)]
    for weights in plans:
     if len(D)>3500:continue
     z=solve(D,seed//2%128,t,p,weights)
     if z:
      rec=dict(N=n,seed=seed,p=p,t=t,qs=qs,es=es,categories=c.tolist(),terms=z);out[n]=rec;print('FOUND',n,seed,p,t,weights,es,flush=True);json.dump(out,open(P/'clifford_candidates.json','w'),indent=2);break
