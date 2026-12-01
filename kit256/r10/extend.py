import search_small as z,sys,numpy as np,sympy as sp,itertools as it,json
import search as old
base=old.group
def group(q):
 if q not in (49,81,121):return base(q)
 p=sp.factorint(q);l=int(q**.5);d=next(i for i in range(2,l) if pow(i,(l-1)//2,l)==l-1);dig=np.array([(i%l,i//l) for i in range(q)]);pw=np.array([1,l]);diff=((dig[None,:,:]-dig[:,None,:])%l)@pw;rev=((-dig)%l)@pw;cat=np.zeros(q,int);return diff,cat,rev
old.group=group
out={}
for p,a,b,targets in [(833,49,17,[(1,5884,1278),(1,7388,2030),(1,4076,374),(4,20428,3558)]),(1089,9,121,[(1,7628,1638),(2,20428,5862)]),(513,27,19,[(1,4076,1014),(1,7148,2550),(1,7628,2790)])]:
 for e,f in it.product(sp.divisors(a-1),sp.divisors(b-1)):
  if (e+1)*(f+1)>26:continue
  for sym in [True,False]:
   try:v=z.catalog(a,b,e,f,sym)
   except ValueError:continue
   if v is None:continue
   W,D,g=v
   if not W or not D:continue
   print(p,e,f,sym,len(W),len(D),flush=True)
   for h,n,s in targets:
    if n in out:continue
    ans=z.solve(W,D,h,((s-2)//4)%32,p)
    if ans:
     rec=dict(N=n,s=s,p=p,h=h,qs=[a,b],es=[e,f],gs=g,dm=ans[0],wm=ans[1],sym=sym);out[n]=rec;print('FOUND',rec,flush=True);json.dump(out,open('extended_candidates.json','w'),indent=2)
