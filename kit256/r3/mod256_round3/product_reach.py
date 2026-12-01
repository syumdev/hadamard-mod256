from product import *
import collections,sys,math
import sympy as sp
old=collections.defaultdict(dict)
for l in open('old_catalog.txt'):
 a=l.split();old[tuple(map(int,a[2:8]))][int(a[0])]=a
remain=json.load(open('remaining_orders.json')); mx=max(remain)//4; residues={n%256 for n in remain}
Ts={17:golay17(),59:turyn59()}
for l in open('ternaryresults'):
 p,e,g,*ids=map(int,l.split());Ts[p]=ternary(p,e,g,ids)
Ws={}
for l in open('wordsym'):
 q,d,*ms=l.split();q,e,g=map(int,d.split(':'));Ws[q]=words(q,e,g,list(map(int,ms)))
# Include exact sparse T sequences and modular residue T from the UMHT quadratic construction.
for p in range(131,mx//3+1,128):
 if sp.isprime(p):Ts[p]=ternary(p,2,int(sp.primitive_root(p)),[0,2,4])
# Local quaternion products only have zero residual here. Row sums are sufficient for cross-group search.
perms=list(itertools.permutations(range(4)));signs=np.array(list(itertools.product([1,-1],repeat=4)))
def variants(v):return np.unique(np.concatenate([v[list(p)][None,:]*signs for p in perms],axis=0),axis=0)
def keys(r,m):
 for s in signs:
  rr=(r*s)%256; S=(int(rr.sum())-4*m)%256;n=4*m%256
  if (2*S+n)%256:continue
  ar=min(tuple(sorted((int(y)-int(x))%256 for y in rr)) for x in rr)
  yield (n,S,*ar)
new=collections.defaultdict(dict);pairs=0
for p,T in Ts.items():
 if p<100:qs=set(range(65,mx//p+1,64))|set(Ws)
 else:qs=set(Ws)
 for q in qs:
  m=p*q
  if m>mx or 4*m%256 not in residues or math.gcd(p,q)!=1:continue
  if q in Ws:W=Ws[q]
  else:
   W=np.ones((q,4),dtype=int);W[0,0]=-1
  # large T has mod64 scalar, W mod256 scalar. W is symmetric.
  a=variants(T.sum(axis=0));b=variants(W.sum(axis=0));rr=qmul(a[:,None,:],b[None,:,:]).reshape(-1,4)
  rr=np.unique(np.sort(np.minimum(rr%256,(-rr)%256),axis=1),axis=0)
  for r in rr:
   for key in keys(r,m):new[key][m]=(p,q,r.tolist())
  pairs+=1
print('products',pairs,'new keys',len(new),'overlap',len(set(new)&set(old)),flush=True)
for n in remain:
 L=n//4
 for k,ns in new.items():
  if k[0]!=n%256:continue
  sizes=set(ns)|set(old.get(k,{}));sizes={m for m in sizes if m<=L}
  if not set(ns)&sizes:continue
  dp=[-1]*(L+1);dp[0]=0
  for m in sorted(sizes):
   for j in range(m,L+1):
    if dp[j]<0 and dp[j-m]>=0:dp[j]=m
  if dp[L]>=0:
   a=[];j=L
   while j:a.append(dp[j]);j-=dp[j]
   if not any(m in ns and m not in old.get(k,{}) for m in a):continue
   print('NEW REACH',n,k,collections.Counter(a),[(m,ns.get(m),old.get(k,{}).get(m)) for m in set(a)],flush=True);break
