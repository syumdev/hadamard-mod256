import sys,numpy as np,itertools as it,sympy as sp,json
from scipy.optimize import milp,LinearConstraint,Bounds
sys.path.insert(0,'../mod256_round8');from search import tbl
left=[4076,5884,7148,7388,7628,20428]
def seed(n):return n>=4 and (sp.isprime(n-1) or sp.isprime(n//2-1))
def cat(a,b,e,f):
 p=a*b;k=(e+1)*(f+1);X,ca,na,ga=tbl(a,e);Y,cb,nb,gb=tbl(b,f);neg=[(f+1)*na[i]+nb[j] for i,j in it.product(range(e+1),range(f+1))];orb=[i for i in range(k) if i<=neg[i]]
 if len(orb)>18:return None
 mp=np.array([orb.index(min(i,neg[i])) for i in range(k)]);w=np.kron(np.bincount(ca),np.bincount(cb));T=np.stack([np.kron(X[i//(f+1)],Y[i%(f+1)]) for i in orb[1:]])
 D={}
 for st in range(0,1<<len(orb),4096):
  m=np.arange(st,min(st+4096,1<<len(orb)),dtype=np.int64);bits=(m[:,None]>>mp)&1;r=p-2*bits@w;sel=(r%128==1);bits=bits[sel];r=r[sel]
  if len(r)==0:continue
  v=1-2*bits;sig=((p-np.einsum('bi,tij,bj->bt',v,T,v,optimize=True))//4)%64
  masks=bits@(1<<np.arange(k,dtype=object));par=((r-p)//128)%2
  for i in range(len(r)):D.setdefault((int(par[i]),bytes(sig[i].astype(np.uint8))),int(masks[i]))
 return D,[ga,gb]
def solve(D,t,k):
 # E8 tensor symmetric Sylvester H_w, w in {1,2,4,8,...}, all commute? H4 and H2 tensored I do commute if nested tensor H2. Choose U_w=H2^⊗logw ⊗I.
 if len(D)>2500:return None
 keys=list(D);ds=[];mult=[]
 for w in [1,2,4,8]:
  if w>t//8:continue
  for key in keys:ds.append((w,key));mult.append(w)
 d=len(keys[0][1]);n=len(ds)
 A=np.zeros((d+2,n+d+1));A[0,:n]=1;A[1,:n]=[w*k[0] for w,k in ds];A[1,n]=-2
 A[2:,:n]=np.array([np.array(list(k[1]))*w%64 for w,k in ds]).T;A[2:,n+1:]=-64*np.eye(d)
 v=np.array([8,0]+[k]*d);cap=np.array([8]*n+[t]+[8]*d);cost=np.array(mult+[0]*(d+1),float)
 sol=milp(cost,integrality=np.ones(len(cap)),bounds=Bounds(np.zeros(len(cap)),cap),constraints=LinearConstraint(A,v,v),options={'time_limit':0.6,'mip_rel_gap':0.0})
 if sol.x is None:return None
 x=np.rint(sol.x).astype(int)
 if not np.array_equal(A@x,v):return None
 return [(w,D[key]) for w,key in [ds[i] for i in np.repeat(np.arange(n),x[:n])]]
out={}
for p in range(129,max(left)//16+1,128):
 tg=[(t,n,n-t*(p-1)) for n in left if n not in out for t in (16,32,64) if seed(n-t*(p-1))]
 if not tg:continue
 for a in sp.divisors(p):
  b=p//a
  if a>b or not all(q==1 or sp.isprime(q) or q in (9,25,27) for q in (a,b)):continue
  for e,f in it.product([0] if a==1 else sp.divisors(a-1),[x for x in sp.divisors(b-1) if x<=32]):
   if (e+1)*(f+1)>40:continue
   z=cat(a,b,e,f)
   if z is None:continue
   D,g=z
   if not D:continue
   print(p,a,b,e,f,len(D),flush=True)
   for t,n,s in tg:
    if n in out:continue
    ans=solve(D,t,s//4%64)
    if ans:
     rec=dict(N=n,s=s,p=p,t=t,qs=[a,b],es=[e,f],gs=g,terms=ans);out[n]=rec;print('FOUND',rec,flush=True);json.dump(out,open('weighted_direct_candidates.json','w'),indent=2)
