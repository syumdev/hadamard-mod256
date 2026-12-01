import pathlib,json,sympy as sp
P=pathlib.Path(__file__).parent; orders=json.load(open(P/'prior_remaining_orders.json')); patches=json.load(open(P/'patch_catalog.json')); result=json.load(open(P/'patch_candidates.json')); N=max(orders)
patches=[r for r in patches if r['t']*(r['p']-1)<N and all(sp.isprime(x) or x in (9,25,27) for x in (r['a'],r['b']))]
def seed(n):
 if sp.isprime(n-1):return ['I',n-1]
 if sp.isprime(n//2-1):return ['II',n//2-1]
 return None
R={}
for n in range(4,N+1,8):
 if seed(n):R[n,4]=R[n,2]={'seed':seed(n),'s':n,'steps':[]};continue
 for t in (4,2):
  for p in patches:
   if p['t']!=t or p['residue']!=n%256:continue
   s=n-t*(p['p']-1)
   if (s,t) in R:
    old=R[s,t];R[n,t]={'seed':old['seed'],'s':old['s'],'steps':old['steps']+[p]};break
  if (n,4) in R:R[n,2]=R[n,4]
new={n:R[n,2] for n in orders if str(n) not in result and (n,2) in R};print('new',new);json.dump(new,open(P/'closure_certificates.json','w'),indent=2)
print('remaining',[n for n in orders if str(n) not in result and n not in new])
