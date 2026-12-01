import sys,itertools as it, numpy as np,sympy as sp,json
from scipy.optimize import milp,LinearConstraint,Bounds
sys.path.insert(0,'/mnt/data/mod256_round8');from search import tbl
left=[4076,5884,7148,7388,7628,20428]
def catalog(a,b,e,f,sym):
 p=a*b;k=(e+1)*(f+1);X,ca,na,ga=tbl(a,e);Y,cb,nb,gb=tbl(b,f)
 neg=[(f+1)*na[i]+nb[j] for i,j in it.product(range(e+1),range(f+1))];orb=[i for i in range(k) if i<=neg[i]]
 mp=np.array([orb.index(min(i,neg[i])) for i in range(k)]) if sym else np.arange(k);l=max(mp)+1
 if l>19:return None
 w=np.kron(np.bincount(ca),np.bincount(cb));T=np.stack([np.kron(X[i//(f+1)],Y[i%(f+1)]) for i in orb[1:]])
 W={};D={}
 for st in range(0,1<<l,4096):
  m=np.arange(st,min(st+4096,1<<l),dtype=np.int64);bits=(m[:,None]>>mp)&1;r=p-2*bits@w;sel=(r%64==1);bits=bits[sel];r=r[sel]
  if len(r)==0:continue
  v=1-2*bits;sig=((p-np.einsum('bi,tij,bj->bt',v,T,v,optimize=True))//4)%32
  masks=bits@(1<<np.arange(k,dtype=object));par=((r-1)//64)%2
  for i in range(len(r)):
   W.setdefault((int(par[i]),bytes(sig[i].astype(np.uint8))),int(masks[i]))
   if bits[i,0]==0 and np.array_equal(bits[i],bits[i,neg]):D.setdefault((int(par[i]),bytes(((sig[i]-bits[i,orb[1:]])%32).astype(np.uint8))),int(masks[i]))
 return W,D,[ga,gb]
def solve(W,D,h,k,p):
 Wk=list(W);Dk=list(D);d=len(Wk[0][1]);n=len(Wk);m=len(Dk);par=((h-1)*(p-1)//64)%2
 if h==1:
  for (a,s),mask in D.items():
   z=(a^par,bytes((k-x)%32 for x in s))
   if z in W:return mask,[W[z]]
  return None
 if h==2:
  if n*m>1000000:return None
  for (a,s),mask in D.items():
   for (b,u),wm in W.items():
    z=(a^b^par,bytes((k-x-y)%32 for x,y in zip(s,u)))
    if z in W:return mask,[wm,W[z]]
  return None
 if n+m>3000:return None
 A=np.zeros((d+3,n+m+d+1));A[0,:n]=1;A[1,n:n+m]=1;A[2,:n+m]=[i[0] for i in Wk+Dk];A[2,n+m]=-2
 A[3:,:n+m]=np.array([list(i[1]) for i in Wk+Dk]).T;A[3:,n+m+1:]=-32*np.eye(d)
 v=np.array([h,1,par]+[k]*d);cap=np.array([h]*n+[1]*m+[h]+[h+1]*d)
 z=milp(np.zeros(len(cap)),integrality=np.ones(len(cap)),bounds=Bounds(np.zeros(len(cap)),cap),constraints=LinearConstraint(A,v,v),options={'time_limit':0.3,'mip_rel_gap':0.0})
 if z.x is None:return None
 q=np.rint(z.x).astype(int)
 if not np.array_equal(A@q,v):return None
 return D[Dk[np.flatnonzero(q[n:n+m])[0]]],[W[Wk[i]] for i in np.repeat(np.arange(n),q[:n])]
if __name__=='__main__':
 out={}
 for p in range(65,max(left)//4+1,64):
  targets=[(h,n,n//2-2*h*(p-1)) for n in left if n not in out for h in (1,2,4,8) if n//2-2*h*(p-1)>2 and sp.isprime(n//2-2*h*(p-1)-1)]
  if not targets:continue
  for a in sp.divisors(p):
   b=p//a
   if a>b or not all(q==1 or sp.isprime(q) or q in (9,25,27) for q in (a,b)):continue
   for e,f in it.product([0] if a==1 else [x for x in sp.divisors(a-1) if x<=16],[x for x in sp.divisors(b-1) if x<=32]):
    if (e+1)*(f+1)>36 or (e+1)*(f+1)<3:continue
    for sym in (True,False):
     tg=[z for z in targets if sym or z[0]<=4];
     if not tg:continue
     z=catalog(a,b,e,f,sym)
     if z is None:continue
     W,D,g=z
     if not W or not D:continue
     print('CAT',p,a,b,e,f,sym,len(W),len(D),flush=True)
     for h,n,s in tg:
      if n in out:continue
      k=((s-2)//4)%32;z=solve(W,D,h,k,p)
      if z:
       rec=dict(N=n,s=s,p=p,h=h,qs=[a,b],es=[e,f],gs=g,dm=z[0],wm=z[1],sym=sym);out[n]=rec;print('FOUND',rec,flush=True);json.dump(out,open('small_candidates.json','w'),indent=2)
